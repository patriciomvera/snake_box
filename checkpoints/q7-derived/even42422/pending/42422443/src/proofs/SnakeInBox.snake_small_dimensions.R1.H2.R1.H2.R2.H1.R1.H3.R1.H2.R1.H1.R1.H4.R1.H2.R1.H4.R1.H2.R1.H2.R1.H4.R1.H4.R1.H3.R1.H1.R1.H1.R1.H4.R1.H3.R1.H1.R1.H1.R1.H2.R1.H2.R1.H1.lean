import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 15772115117) (lf 139653010292862) (lf 15772115117) (lf 15772115117)) (node (lf 14832738445) (lf 1112496870838009888) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 999920069864292366) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855301943827497320592) (lf 9371720695450234617886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008923978503880856) (lf 630578723212591112) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615707) (lf 7231916395095520575514) (lf 8389615707) (lf 8389615707))) (node (node (lf 32437673615379) (lf 123158389964846) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953542829) (lf 131956429291584) (lf 12953542829) (lf 12953542829)) (node (lf 8265145767599913156766) (lf 8707854069482969071624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178765) (lf 8781532981377116962864) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910169) (lf 16107962435) (lf 106113677910169) (lf 106113677910169)) (node (lf 811075) (lf 999876089398845452) (lf 811075) (lf 811075)) (node (lf 1117019166727536808) (lf 8707754992490189996044) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3506491))) (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 15906218125) (lf 1080958478769815576) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 1112511165563125808) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 129752707727386) (lf 2007219) (lf 2007219))) (node (node (lf 25840603750407) (lf 123158389817372) (lf 25840603750407) (lf 25840603750407)) (node (lf 466967) (lf 8412553059507934543912) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 107761266884616) (lf 14967087323) (lf 14967087323)) (node (lf 70926889607261) (lf 8191246166121964421146) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 51129237069837) (lf 1116999922052169780) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980025501) (lf 139654084690046) (lf 16980025501) (lf 16980025501)) (node (lf 8634112179769926238370) (lf 1062926485121253388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408153) (lf 8191246189211708604484) (lf 3408153) (lf 3408153))) (node (node (lf 8265006124671624773776) (lf 139654084452478) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 135800423710734) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958123) (lf 1062926486464200716) (lf 1958123) (lf 1958123)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 3309953) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 7895918118056491204636) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364932) (lf 1112511167039520838) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 122057602613296) (lf 7852564565) (lf 7852564565))) (node (node (lf 10109185075051814371347) (lf 1144021518340046878) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023575) (lf 8412670155297269645356) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 8781343808202534502408) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 7231916398394055458848) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 882780298319126536) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 7305604284502109274124) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211553) (lf 1062958370958999622) (lf 3211553) (lf 3211553))) (node (node (lf 10773132750418941853700) (lf 123156577779752) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1477224663142154308) (lf 13288128563) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104396091565) (lf 1071941381091704846) (lf 139104396091565) (lf 139104396091565)) (lf 3490133))) (node (node (node (lf 1122313) (lf 125357412974692) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 1008905283046899740) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 1112518865097424988) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 13288603718) (lf 974951) (lf 974951))) (node (node (lf 1261025489527685128) (lf 878307491996762156) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526441) (lf 1008908583192444980) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 882780299124572168) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 8781541979780278698016) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999887088878043286) (lf 123159530987604) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 70922862534705) (lf 1112473779751305228) (lf 70922862534705) (lf 70922862534705)) (node (lf 16712081639) (lf 792710505600253964) (lf 16712081639) (lf 16712081639)) (node (lf 3326257) (lf 129750962896976) (lf 3326257) (lf 3326257))) (node (node (lf 2751782921) (lf 131953476108340) (lf 2751782921) (lf 2751782921)) (node (lf 1486246157188874250) (lf 2023552) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 1648386740300103726) (lf 1071953475719790606) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 128655344107682) (lf 138554572406908) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714439) (lf 1062937480976498720) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 1071978764487606286) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1008905283181117470) (lf 483379) (lf 483379)) (node (lf 1117015867118911640) (lf 792708304429236232) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833403) (lf 8191147086930162090010) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590957989897477251082) (lf 1116999921649516590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16980074677) (lf 9371972920119112007752) (lf 16980074677) (lf 16980074677)) (node (lf 9371950412022486253726) (lf 8781650052977196253192) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293453) (lf 8707755012281399296048) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454623) (lf 139653010710654) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 1112518859728715788) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 999876089399083020) (lf 7449976939) (lf 7449976939)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 1080966175351324696) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 1112497972765573188) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 107762877497376) (lf 2056403) (lf 2056403))) (node (node (lf 9961448981879698046982) (lf 1135014318951071772) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564857) (lf 1135030262674980904) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 122054918258696) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227619420) (lf 990876586591518746) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88521223397517) (lf 900827140340645946) (lf 88521223397517) (lf 88521223397517)) (node (lf 1135012671697354908) (lf 630578722608611336) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6778806341) (lf 87970325725196) (lf 6778806341) (lf 6778806341)) (node (lf 3522841) (lf 990899676335702084) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 123155504037912) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 107760126033934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792478821) (lf 11811553294) (lf 68726792478821) (lf 68726792478821)) (lf 3195211))) (node (node (node (lf 1006706695) (lf 107212853870620) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410598) (lf 6862963500321660567580) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 108863664685126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 108864805060676) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 878307491728326696) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 1117015864433901612) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 720650712538939400) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711704186634747966) (lf 8191147090228696973344) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165839) (lf 1135014321366990912) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 891811141637423112) (lf 12953575583) (lf 12953575583)) (node (lf 13208400238163494748198) (lf 8707556834106585333772) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227941) (lf 8781641079862801956934) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927599370633220) (lf 954857688666898476) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 13490512069) (lf 974928) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167084) (lf 891800691847462926) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424599))) (node (node (node (lf 9740205152082650513412) (lf 16107724944) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849681) (lf 9150422815860589019164) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430052505) (lf 630578715562180616) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 15972810832) (lf 2023655) (lf 2023655))) (node (node (lf 1261038684137005064) (lf 123158389948460) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16711622825) (lf 9371846808334429126708) (lf 16711622825) (lf 16711622825)) (node (lf 1576329145188270110) (lf 882780302345797640) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3162371) (lf 1062937480238071840) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 1117009268907638868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575601) (lf 792710508217499660) (lf 12953575601) (lf 12953575601)) (node (lf 16712081637) (lf 8781442889593360089100) (lf 16712081637) (lf 16712081637)) (node (lf 3506485) (lf 1071986462277091436) (lf 3506485) (lf 3506485))) (node (node (lf 31339370061833) (lf 123158188392512) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925325) (lf 1112497969947000858) (lf 1925325) (lf 1925325)) (node (lf 132507192058063) (lf 999906875724562446) (lf 132507192058063) (lf 132507192058063)) (lf 3375461)))) (node (node (node (node (lf 548871) (lf 3342703) (lf 548871) (lf 548871)) (node (lf 7315267629) (lf 6420169582758764707864) (lf 7315267629) (lf 7315267629)) (node (lf 22549241928) (lf 882803945067020336) (lf 22549241928) (lf 22549241928)) (node (lf 958563) (lf 130850474541070) (lf 958563) (lf 958563))) (node (node (lf 9887652997285959254020) (lf 878294296783290396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1532083) (lf 9371846796239801221150) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 990866690986328072) (lf 8255152219) (lf 8255152219)) (node (lf 16980598971) (lf 882790194729222170) (lf 16980598971) (lf 16980598971))) (node (node (lf 837756402579759250) (lf 878307492533633076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953493677) (lf 131956429455444) (lf 12953493677) (lf 12953493677)) (node (lf 15101304993) (lf 693631310173945868) (lf 15101304993) (lf 15101304993)) (node (lf 3244303) (lf 1062946276331094064) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938193) (lf 1135032463510175844) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940559313576148996) (lf 76974404296716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255299691) (lf 8191345237617185357836) (lf 8255299691) (lf 8255299691)) (lf 3195205))) (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 61027123601455) (lf 9371846792941266337816) (lf 61027123601455) (lf 61027123601455)) (node (lf 1531287650685304900) (lf 1112518863486812228) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007157) (lf 122056528871456) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773257) (lf 878304192522305566) (lf 97317584773257) (lf 97317584773257)) (node (lf 1564851) (lf 7822257251347178405932) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 5903651732698609958920) (lf 16846119067) (lf 16846119067)) (node (lf 16980599005) (lf 84670985928730) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572230797) (lf 131954483085370) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9127223304) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 9395896332) (lf 7852564549) (lf 7852564549)) (node (lf 3326235) (lf 8707854102468317904964) (lf 3326235) (lf 3326235))) (node (node (lf 6778363939) (lf 954848892573876252) (lf 6778363939) (lf 6778363939)) (node (lf 8486430125394151096454) (lf 12013748250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517284) (lf 14764703758) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))) (node (node (node (lf 2617368583) (lf 107214061830190) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134471) (lf 120954265763920) (lf 14430134471) (lf 14430134471)) (node (lf 16980549845) (lf 129755526299716) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 123158389915688) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 9371972904725949218860) (lf 4362543129) (lf 4362543129)) (node (lf 8265136760400524181660) (lf 8781370829800298774536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1148555360443678942) (lf 8117450185926272122912) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86441664369572614550798358) (lf 123158725681224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 1071955126732570632) (lf 17114325179) (lf 17114325179)) (node (lf 16040911047) (lf 7231844329804901122060) (lf 16040911047) (lf 16040911047)) (node (lf 3457321) (lf 999907977518104646) (lf 3457321) (lf 3457321))) (node (node (lf 6912598055) (lf 131952939237420) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 16577691740) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 1071944679626637326) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539291))) (node (node (node (lf 84122371432581) (lf 878287699444989976) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030833297) (lf 1035951070067343388) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239449) (lf 6493884492663606050824) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 130856648556636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349897) (lf 131954482970668) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957909018) (lf 1080973874214535226) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862863) (lf 8707754990291166740488) (lf 140202833862863) (lf 140202833862863)) (node (lf 3416479) (lf 8781650066171335786528) (lf 3416479) (lf 3416479))) (node (node (lf 35736342732825) (lf 1026938375871692886) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526433) (lf 891789696731340812) (lf 12953526433) (lf 12953526433)) (node (lf 16711983273) (lf 8117450174931155845132) (lf 16711983273) (lf 16711983273)) (lf 3424567)) (node (node (lf 11342766217) (lf 1135017066924834888) (lf 11342766217) (lf 11342766217)) (node (lf 1794243) (lf 1112511164086730778) (lf 1794243) (lf 1794243)) (node (lf 140203773485287) (lf 990900775847247886) (lf 140203773485287) (lf 140203773485287)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 11879686285) (lf 1008892088638734360) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 1112497971423395888) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 108861986488346) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918820095555379332) (lf 878307490923020316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852204085) (lf 1144046257351671838) (lf 7852204085) (lf 7852204085)) (node (lf 6376087579) (lf 74775380738056) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 8781532969282489057306) (lf 16846119099) (lf 16846119099))) (node (node (lf 981886983952621714) (lf 123158390014004) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980123821) (lf 131956697989220) (lf 16980123821) (lf 16980123821)) (node (lf 7181492323) (lf 891789696731037708) (lf 7181492323) (lf 7181492323)) (node (lf 3358995) (lf 8707863098672456384560) (lf 3358995) (lf 3358995))) (node (node (lf 123708011454617) (lf 1135033563021803622) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412634141899923931268) (lf 1466382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 8707863078881247084556) (lf 16846266603) (lf 16846266603)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 11142112670088899641358) (lf 1135039057694261272) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832804037) (lf 108863664291910) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 107763951239216) (lf 8121131061) (lf 8121131061))) (node (node (lf 96767761850504) (lf 1026927928028200990) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564823) (lf 1080973873275011116) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 693629114774667272) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980484317) (lf 8707863086577828479002) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832378013) (lf 900827140743299136) (lf 14832378013) (lf 14832378013)) (node (lf 8523358271) (lf 1112473779482869768) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 130851279847436) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440927) (lf 1062957272789778500) (lf 3440927) (lf 3440927))) (node (node (lf 6778429481) (lf 774706006990356510) (lf 6778429481) (lf 6778429481)) (node (lf 44535120453701) (lf 11812134960) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399468076) (lf 1048590) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293521))) (node (node (node (lf 13355786375) (lf 109964250185800) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381430824) (lf 6862972507520915324956) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631495) (lf 999920075568562268) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 120959567364166) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 1026943872020545582) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976408625308) (lf 792708306576998408) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 882793496485330976) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326811) (lf 1117002671837872200) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 12013633548) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 8781370831999322030092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 1062970465587003472) (lf 3457327) (lf 3457327))) (node (node (lf 15503581351) (lf 123156980432942) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 15838666860) (lf 1646729) (lf 1646729)) (node (lf 69826438324271) (lf 96762392346638) (lf 69826438324271) (lf 69826438324271)) (lf 3342685))) (node (node (node (lf 7379382255801213173892) (lf 878300893584719896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607889) (lf 9371702681051725103134) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141145) (lf 8117197971152999383048) (lf 15101141145) (lf 15101141145)) (node (lf 2039993) (lf 14899216478) (lf 2039993) (lf 2039993))) (node (node (lf 828750302635278472) (lf 878300895061114926) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2056379) (lf 9298185936127558189114) (lf 2056379) (lf 2056379)) (node (lf 140202699579599) (lf 1062924286098538504) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178761) (lf 882802289357127728) (lf 3178761) (lf 3178761))) (node (node (lf 1297071879269613592) (lf 1144031966183538774) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1597507) (lf 98415686582284) (lf 1597507) (lf 1597507)) (node (lf 16711753897) (lf 882782501369053196) (lf 16711753897) (lf 16711753897)) (lf 3359035)) (node (node (lf 12416524425) (lf 123159664787542) (lf 12416524425) (lf 12416524425)) (node (lf 14832738501) (lf 1112485875721568288) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762366017742) (lf 108860241657870) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539303))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 102266259734690) (lf 131956697333860) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480269) (lf 98417028759584) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 1062970465587003406) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 106507) (lf 123158389784600) (lf 106507) (lf 106507)) (node (lf 8855301943827497287824) (lf 7895990176750040891422) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253227672) (lf 9126920200) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 7305703371390492999706) (lf 8389615675) (lf 8389615675))) (node (node (lf 50029859659795) (lf 1026927929101942830) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953542813) (lf 1144046259633373248) (lf 12953542813) (lf 12953542813)) (node (lf 9371954918371161194654) (lf 8781641045777941495816) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195149) (lf 891809488611885104) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954585) (lf 16107962563) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 999897532962947084) (lf 1614019) (lf 1614019)) (node (lf 1117024664419893416) (lf 8781541968785162420236) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3522875))) (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 6862999526919656341528) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 891820483057057843) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 130852219371546) (lf 2056439) (lf 2056439))) (node (node (lf 1215988393071165446) (lf 1026927927893983260) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516119) (lf 1008916278968647720) (lf 516119) (lf 516119)) (node (lf 14832853203) (lf 108860778528776) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019293) (lf 8707755000186771390490) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521677) (lf 1135014320561684532) (lf 51129505521677) (lf 51129505521677)) (node (lf 16979959965) (lf 9298276031209849946212) (lf 16979959965) (lf 16979959965)) (node (lf 1876069) (lf 1071933684510212108) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 8707755023276515573828) (lf 3424537) (lf 3424537))) (node (node (lf 8265006124671624741008) (lf 1135043458626453624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56629748359175) (lf 135801497583630) (lf 56629748359175) (lf 56629748359175)) (node (lf 1925347) (lf 1071933685718958092) (lf 1925347) (lf 1925347)) (lf 3490121))) (node (node (node (lf 13221568645) (lf 13087408139) (lf 13221568645) (lf 13221568645)) (node (lf 131404458762415) (lf 1008893188418813980) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 1062958375723958342) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 129754184122416) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 878296496611885096) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 9298113870836938735660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846287667228) (lf 6493974564656153624584) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 70927023726655) (lf 7305703374689027883040) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 52229017165851) (lf 1035935129564659776) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 882803942382665736) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260036) (lf 693631313797922828) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277089) (lf 108860241739846) (lf 3277089) (lf 3277089))) (node (node (lf 10773348927599370633250) (lf 131952670801960) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1477220814650114056) (lf 13289021510) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507057627309) (lf 84670985486350) (lf 132507057627309) (lf 132507057627309)) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 126456924602470) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030849705) (lf 1008908581581832220) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255881) (lf 1071977665580089436) (lf 15101255881) (lf 15101255881)) (node (lf 974935) (lf 14764703824) (lf 974935) (lf 974935))) (node (node (lf 1261038684137005078) (lf 900827139401121836) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526425) (lf 9150422829054728552500) (lf 12953526425) (lf 12953526425)) (node (lf 1576329145188302934) (lf 8117450172732132589576) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1729453183866994808) (lf 891800695740088352) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 8191210140627843104918) (lf 1026937276360065108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862469153) (lf 806232303625043980) (lf 70922862469153) (lf 70922862469153)) (node (lf 16175128777) (lf 8117360102938608271372) (lf 16175128777) (lf 16175128777)) (node (lf 3375413) (lf 130850474541136) (lf 3375413) (lf 3375413))) (node (node (lf 3825606697) (lf 900822189719748666) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 882803943590625306) (lf 1695949) (lf 1695949)) (node (lf 1648386740300070958) (lf 891820483057057806) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3342687)))) (node (node (node (node (lf 90119) (lf 3211631) (lf 90119) (lf 90119)) (node (lf 128655344124066) (lf 139654084034686) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 1071944679626792992) (lf 16040845519) (lf 16040845519)) (node (lf 16175177905) (lf 122054381387790) (lf 16175177905) (lf 16175177905))) (node (node (lf 1206980094170578948) (lf 1135014318682636312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 417827) (lf 1008908581716049950) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 882780298318823432) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 8707655920994969059354) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590957988797898440714) (lf 1135014320159031342) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12550774941) (lf 9371981927318366765128) (lf 12550774941) (lf 12550774941)) (node (lf 15101321437) (lf 1062924287440945160) (lf 15101321437) (lf 15101321437)) (node (lf 3326221) (lf 8781541988576371720240) (lf 3326221) (lf 3326221))) (node (node (lf 88521223381137) (lf 1035953271707844708) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 1071955127001006092) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 1062926485121794060) (lf 7315742819) (lf 7315742819)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 107764152664132) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 108862389141536) (lf 2056371) (lf 2056371))) (node (node (lf 88520417976457) (lf 1144021518205829148) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515687) (lf 9298185926231953539112) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 129751499767816) (lf 16846151899) (lf 16846151899)) (node (lf 14020088513050675347548) (lf 999883785980477466) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805813403) (lf 954870335869190202) (lf 10805813403) (lf 10805813403)) (node (lf 1135012671697289372) (lf 1112466082901360648) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 64328745918533) (lf 96766418878476) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162395) (lf 1071964470836330564) (lf 3162395) (lf 3162395))) (node (node (lf 1859747) (lf 131951597060120) (lf 1859747) (lf 1859747)) (node (lf 12027736550504384708614) (lf 135802839924750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930565189677) (lf 13153894414) (lf 59930565189677) (lf 59930565189677)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 107212988088350) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 7822194192156302082076) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 135802974634054) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 13153992772) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 900827139132686376) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 1135030262943416364) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 8117288043145546956808) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634616894) (lf 8707655924293503942688) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 1144021520621748288) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 98415418146824) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012120989734) (lf 8781343810401557757964) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3309861) (lf 990900778263347270) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 963864887921655852) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 2023504) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855504637150434525356) (lf 990879885126008846) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473751))) (node (node (node (lf 9740205152083657170950) (lf 136352529252472) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030833321) (lf 1080973872201269276) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868569) (lf 76974940848136) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 1048656) (lf 2023639) (lf 2023639))) (node (node (lf 88520954929289) (lf 1026927928967725100) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 131956429193268) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 891787498379329544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195139) (lf 8707854082677108604960) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 1112485874379390988) (lf 12953575585) (lf 12953575585)) (node (lf 16175112393) (lf 792710508821479436) (lf 16175112393) (lf 16175112393)) (lf 3522869)) (node (node (lf 10920724719606218145800) (lf 131954281414720) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695939) (lf 135800021450778) (lf 1695939) (lf 1695939)) (node (lf 132507192058031) (lf 1062957271447273486) (lf 132507192058031) (lf 132507192058031)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 59926672416781) (lf 6641530511643681980440) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549241928) (lf 882802291974373424) (lf 22549241928) (lf 22549241928)) (node (lf 958547) (lf 87971265249306) (lf 958547) (lf 958547))) (node (node (lf 95118293082253) (lf 878296495806578716) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 9298122870339612098590) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 999873890375286792) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 8117450182627737239578) (lf 17114816747) (lf 17114816747))) (node (node (lf 981871590655615122) (lf 900827139937992756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953493661) (lf 9298185950421209350228) (lf 12953493661) (lf 12953493661)) (node (lf 123709958095008) (lf 720652908340822028) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260687) (lf 8191345257408394657840) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 1144039662764933220) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 98415686975500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13355992209000642732130) (lf 8707854071681992327180) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 1008923974476415000) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 1071964475467087940) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 129753110380576) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662154376) (lf 878307491057238046) (lf 87970662154376) (lf 87970662154376)) (node (lf 1466535) (lf 8412553061706957799468) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 6493947543058389352456) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8191345245313766752282) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345243) (lf 1116999922454822970) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 12013600776) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426180) (lf 120955675049996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490077) (lf 8781641078763290329156) (lf 3490077) (lf 3490077))) (node (node (lf 6778429475) (lf 123155772473372) (lf 6778429475) (lf 6778429475)) (node (lf 8486466154191170060422) (lf 12013797408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639370194860933164) (lf 14898937870) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3211601))) (node (node (node (lf 4764852231) (lf 107214464483380) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 9297933718055750565916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 135804450734160) (lf 14967038151) (lf 14967038151)) (node (lf 16980549813) (lf 130855037943876) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1144046258291195948) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344028) (lf 720650715760164872) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1148555360443678910) (lf 8191237162221244547104) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86441664369572064459407374) (lf 1026930679290298440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 98415686041612) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 720652911562194956) (lf 16040911015) (lf 16040911015)) (node (lf 3522857) (lf 8781713137456840015942) (lf 3522857) (lf 3522857))) (node (node (lf 11745435815) (lf 1116987275252531244) (lf 11745435815) (lf 11745435815)) (node (lf 1646789) (lf 14898937907) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 87969520418830) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751733905) (lf 1135030261869674524) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711852233) (lf 7231754255613330292744) (lf 16711852233) (lf 16711852233)) (node (lf 1693419988264583224) (lf 14764998748) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805780617) (lf 1116999921515298860) (lf 10805780617) (lf 10805780617)) (node (lf 1564859) (lf 9371846811632964010042) (lf 1564859) (lf 1564859)) (node (lf 140202833862815) (lf 891787501600555016) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 8781713116566119088160) (lf 3514795) (lf 3514795))) (node (node (lf 1297054836638056472) (lf 131955758227542) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12953460897) (lf 891811141905858572) (lf 12953460897) (lf 12953460897)) (node (lf 16712081609) (lf 8191237151226128269324) (lf 16712081609) (lf 16712081609)) (lf 3473719)) (node (node (lf 101716705222793) (lf 1144024266179592264) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925315) (lf 1062947928685772826) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 999907975236206606) (lf 140203773485231) (lf 140203773485231)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906250925) (lf 1080949682676662296) (lf 15906250925) (lf 15906250925)) (node (lf 5704933395) (lf 98418102501424) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 10335420442) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 900827138327379996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1387172460663054386) (lf 8412490009113151242280) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6107586587) (lf 84671522357256) (lf 6107586587) (lf 6107586587)) (node (lf 9372081034554964132026) (lf 882790197950447642) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 16980123805) (lf 1117018066946818148) (lf 16980123805) (lf 16980123805)) (node (lf 106993846205060452603936802) (lf 76971182768140) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391763) (lf 8781650074967428808752) (lf 3391763) (lf 3391763))) (node (node (lf 123708011454609) (lf 1144040762276560998) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 974862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941739) (lf 8781650055176219508748) (lf 1941739) (lf 1941739)) (lf 3227975))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 11142328850567662002214) (lf 1144046256949018648) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 990900781685899334) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 108863462883376) (lf 8389566565) (lf 8389566565))) (node (node (lf 792721505079361672) (lf 131954482855966) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2023615) (lf 9298059827641410191404) (lf 2023615) (lf 2023615)) (node (lf 1567320846287716436) (lf 8117261021547782684680) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139548161054703836) (lf 8781650062872800903194) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14832345229) (lf 954870336271843392) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 1112477078017802248) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 9396289548) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1071964472044535876) (lf 3490079) (lf 3490079))) (node (node (lf 6778331141) (lf 123155906691102) (lf 6778331141) (lf 6778331141)) (node (lf 40136939708425) (lf 16577331248) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 792718200033984526) (lf 139104396091627) (lf 139104396091627)) (lf 3342673))) (node (node (node (lf 13355901063) (lf 116561319952468) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381414440) (lf 7895990175650529263644) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798001593970114710) (lf 1112511168515915868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 122059079008326) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143619768329) (lf 1135014319756378152) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 131956429144110) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8117360100739585015816) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 891800692518862880) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606352326807) (lf 1135017070347386952) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356162593) (lf 9396215820) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128805) (lf 720652914783420428) (lf 16175128805) (lf 16175128805)) (node (lf 3178801) (lf 1071977664975962192) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 131953073455150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745539) (lf 16577822828) (lf 745539) (lf 745539)) (node (lf 69826438291503) (lf 990888681219162126) (lf 69826438291503) (lf 69826438291503)) (lf 3162463))) (node (node (node (lf 7379454313395251101828) (lf 878304192119652376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7084346957107568115856) (lf 1008900885134540830) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950489) (lf 8190984947447971807240) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9150620990736868098106) (lf 12819325083) (lf 12819325083)) (node (lf 140202699579551) (lf 1071931485487497224) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 8117450194722365145136) (lf 3211529) (lf 3211529))) (node (node (lf 88521357631633) (lf 125359359549540) (lf 88521357631633) (lf 88521357631633)) (node (lf 565315) (lf 135799081926668) (lf 565315) (lf 565315)) (node (lf 1117024664420122824) (lf 891789697402585100) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3391803)) (node (node (lf 828759099802173576) (lf 125359359131748) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906480325) (lf 882793492458659872) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762366017710) (lf 120952453726222) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 128654538801314) (lf 1135032460087623780) (lf 128654538801314) (lf 128654538801314)) (node (lf 1062970472097415308) (lf 135800424103968) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194349) (lf 1071977664975962126) (lf 16175194349) (lf 16175194349))) (node (node (lf 122891) (lf 1026927927625547800) (lf 122891) (lf 122891)) (node (lf 8855301943827363070096) (lf 1008901984646184990) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117010369560772760) (lf 693629111150690312) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523833451) (lf 792718202181648410) (lf 8523833451) (lf 8523833451))) (node (node (lf 50031738740763) (lf 1035935128356700206) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980123835) (lf 131956429357128) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918371161129118) (lf 990866693402886152) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244301) (lf 8117459201921619902512) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910161) (lf 136354475827320) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 999876091076919308) (lf 1630403) (lf 1630403)) (node (lf 1117024664285675688) (lf 891789700623810572) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3350935))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 9150395792063801491480) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 891820490371940420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 10335813658) (lf 2023651) (lf 2023651))) (node (node (lf 1215997189164187654) (lf 131954482839580) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730989123072213014) (lf 9371846801737359360040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 9127460872) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 8781541976481743814682) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1279072873855819802) (lf 1144021519816441908) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 864793395117523100) (lf 630578718045208584) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930162520133) (lf 76974403993612) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473689) (lf 8781541999571487998020) (lf 3473689) (lf 3473689))) (node (node (lf 8265006124671490523280) (lf 1144050657881211000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736550504451858498) (lf 107756703342606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2056427) (lf 10334978062) (lf 2056427) (lf 2056427)) (lf 3539273))) (node (node (node (lf 13221601413) (lf 107215269134347) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 6346436651858344083484) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1112518863621029958) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 130853695766576) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 878300894658461736) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 9371900847131911159852) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 7231844327605877866504) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023595583) (lf 792721500716531744) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 18144022421519) (lf 131954483134528) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575611) (lf 1112496869227397128) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 8191345269503022563398) (lf 3326241) (lf 3326241))) (node (node (lf 10773348923201055637508) (lf 837764098355052588) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1477224663142137864) (lf 655411) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104127590573) (lf 792721498568917006) (lf 139104127590573) (lf 139104127590573)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 16107307019) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783057) (lf 8412553052910864777244) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950551) (lf 135804451029084) (lf 16711950551) (lf 16711950551)) (node (lf 2040055) (lf 14898937936) (lf 2040055) (lf 2040055))) (node (node (lf 1261038683667218440) (lf 954870334929666092) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 9297996781644673400884) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102422495262) (lf 8707745983091911983112) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 1729453183866994752) (lf 990879885126402080) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 999903581619609754) (lf 1035944475614822484) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 11806208975238511067168) (lf 1112477078286237708) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16175128745) (lf 8191147079233580695564) (lf 16175128745) (lf 16175128745)) (node (lf 3391797) (lf 8707863122861712195676) (lf 3391797) (lf 3391797))) (node (node (lf 3288670217) (lf 123157785739322) (lf 3288670217) (lf 3288670217)) (node (lf 1679555) (lf 1112496870435356698) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 107757508788238) (lf 140203907735787) (lf 140203907735787)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 5829873772398985314328) (lf 1417261) (lf 1417261)) (node (lf 130856783569094) (lf 1071944680231256096) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507124990128) (lf 1071986461069115406) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1206988890263601156) (lf 1144021517937393688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417811) (lf 8412553054010376405022) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 891787497707782152) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 8781442897289941483546) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897410068490) (lf 1144021519413788718) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980074669) (lf 1135039060915486792) (lf 16980074669) (lf 16980074669)) (node (lf 123710025212065) (lf 1071931486695702536) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 990888681219424304) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938201) (lf 131956697751652) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042054213) (lf 1071933685114978316) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 1071933684510752780) (lf 8255283307) (lf 8255283307)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 1080969473886257176) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879364) (lf 135802840023108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859763) (lf 10738073632) (lf 1859763) (lf 1859763))) (node (node (lf 97316510998665) (lf 878294296917508126) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 1144046258022760488) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 130851011411976) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 1062934181703188506) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 123158390063162) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135009372759752860) (lf 98415417606152) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7852630117) (lf 107761535320076) (lf 7852630117) (lf 7852630117)) (node (lf 3195163) (lf 107760730112068) (lf 3195163) (lf 3195163))) (node (node (lf 3020234787) (lf 774704907478728732) (lf 3020234787) (lf 3020234787)) (node (lf 8486466157489772093634) (lf 12013142030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478765) (lf 13288128526) (lf 68726792478765) (lf 68726792478765)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 107213659177000) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 1008900885000323100) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248573974) (lf 120952453726259) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 120959433146436) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080563219) (lf 954870334661230632) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 9150611975841031946284) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 8191075019440519381000) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578824415) (lf 8781442900588476366880) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882882575) (lf 954873085252239432) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 135798813491208) (lf 12819325103) (lf 12819325103)) (node (lf 16040911075) (lf 693631317019148300) (lf 16040911075) (lf 16040911075)) (node (lf 3326245) (lf 8707863110767084290118) (lf 3326245) (lf 3326245))) (node (node (lf 3154452519) (lf 123156846215212) (lf 3154452519) (lf 3154452519)) (node (lf 1646791) (lf 14764703795) (lf 1646791) (lf 1646791)) (node (lf 9298240007368015970476) (lf 999887084514967566) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490135))) (node (node (node (lf 9740205152083657170948) (lf 138551552508028) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751766673) (lf 9150485866255372320796) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239497) (lf 5682227753418909384712) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 122060555403356) (lf 2039929) (lf 2039929))) (node (node (lf 10805780631) (lf 131952938418187) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 1135030263480287284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862871) (lf 8117459179931387346952) (lf 140202833862871) (lf 140202833862871)) (node (lf 3252619) (lf 8781641058972081029152) (lf 3252619) (lf 3252619))) (node (node (lf 18144022470681) (lf 1144030866671910996) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 882782497342382092) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175112361) (lf 7305793435686459179020) (lf 16175112361) (lf 16175112361)) (lf 3359031)) (node (node (lf 97318121824393) (lf 123158725263432) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 990890334647713818) (lf 1794255) (lf 1794255)) (node (lf 140203907735759) (lf 1071964470836232206) (lf 140203907735759) (lf 140203907735759)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 6862891440528599253016) (lf 7315234829) (lf 7315234829)) (node (lf 2752593) (lf 1112496871911751728) (lf 2752593) (lf 2752593)) (node (lf 811091) (lf 96767358402586) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 878300893853155356) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 131956429013022) (lf 1466515) (lf 1466515)) (node (lf 6376087635) (lf 1062924286097997832) (lf 6376087635) (lf 6376087635)) (node (lf 17114816731) (lf 8191237158922709663770) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983952629915) (lf 954870335466537012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980123829) (lf 131956429471830) (lf 16980123829) (lf 16980123829)) (node (lf 6913040483) (lf 792710503452491788) (lf 6913040483) (lf 6913040483)) (node (lf 3293455) (lf 8707854091473201627184) (lf 3293455) (lf 3293455))) (node (node (lf 106113677861009) (lf 131956831969382) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 135799082319884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 8781641047976964751372) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 131956428963864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916741) (lf 1071964471440556100) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 130852622024736) (lf 8121131109) (lf 8121131109))) (node (node (lf 96766755176584) (lf 954870333990141982) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466519) (lf 9371783753541599313964) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 7231817306008113594376) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549869) (lf 8707854079378573721626) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805813389) (lf 1135014320964337722) (lf 10805813389) (lf 10805813389)) (node (lf 4362592303) (lf 9127780360) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 122055186694156) (lf 15906676963) (lf 15906676963)) (node (lf 3359007) (lf 990899678751719492) (lf 3359007) (lf 3359007))) (node (node (lf 3557138473) (lf 1026906486611935260) (lf 3557138473) (lf 3557138473)) (node (lf 8486466157489704943750) (lf 11811577904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517228) (lf 15838576654) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244369))) (node (node (node (lf 10134560903) (lf 107214867136570) (lf 10134560903) (lf 10134560903)) (node (lf 1369121227842879528) (lf 9371720694350722990108) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 135805524607056) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 13154385988) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1035935127954047016) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9150422825756193669166) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811278492) (lf 7231916385199915925512) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1148555360443547838) (lf 8707745996286051516448) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357615255) (lf 1035937878545055816) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 135799081385996) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 8117288045344570212364) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 1062958372301406278) (lf 3408175) (lf 3408175))) (node (node (lf 15503532199) (lf 1135001673762045996) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 15838576691) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 882802288551657486) (lf 69826438324327) (lf 69826438324327)) (lf 3195229))) (node (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 132504104607913) (lf 6862945487022662680606) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852185) (lf 7305541231908302716936) (lf 16711852185) (lf 16711852185)) (node (lf 1693423836756623416) (lf 129757271130206) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12416458905) (lf 1135014320024813612) (lf 12416458905) (lf 12416458905)) (node (lf 16845889723) (lf 131956429242426) (lf 16845889723) (lf 16845889723)) (node (lf 140202699612375) (lf 990866690986868744) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 1062937481580478496) (lf 3547567) (lf 3547567))) (node (node (lf 1297071879269629980) (lf 1117010368419266646) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115288670369) (lf 891789700019830796) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081577) (lf 8707745985290935238668) (lf 16712081577) (lf 16712081577)) (lf 3506487)) (node (node (lf 12416589993) (lf 123159530569812) (lf 12416589993) (lf 12416589993)) (node (lf 1925339) (lf 792721498770374688) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 1062958370958917646) (lf 140203773452463) (lf 140203773452463)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1417357) (lf 9297861658262689251352) (lf 1417357) (lf 1417357)) (node (lf 6107619411) (lf 990888681219186736) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 918828892453732493) (lf 954870333855924252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134152768102578) (lf 9371720700947792756776) (lf 134152768102578) (lf 134152768102578)) (node (lf 8255135771) (lf 87970057289736) (lf 8255135771) (lf 8255135771)) (node (lf 2072701) (lf 891797393983979546) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 1035935128759353396) (lf 18143888236557) (lf 18143888236557)) (node (lf 12148121757) (lf 136355549806712) (lf 12148121757) (lf 12148121757)) (node (lf 15504023779) (lf 990868890009583628) (lf 15504023779) (lf 15504023779)) (node (lf 3522835) (lf 8781713125362212110384) (lf 3522835) (lf 3522835))) (node (node (lf 7084274890716363292816) (lf 136355549569144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8412670172895966150788) (lf 2023438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943843) (lf 999876091680899084) (lf 16040943843) (lf 16040943843)) (lf 3375433))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 6641539521041959993372) (lf 11879702695) (lf 11879702695)) (node (lf 16443416773) (lf 1112510067527876678) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 11811815472) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 9371846803936382615596) (lf 1368215) (lf 1368215)) (node (lf 1567303803656110108) (lf 8191047997842755108872) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2089087) (lf 8781713113267584204826) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084556) (lf 963877535526600768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 806241099449761800) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 6493947545257412608012) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 990900775847329862) (lf 3522847) (lf 3522847))) (node (node (lf 6778429485) (lf 131951999713310) (lf 6778429485) (lf 6778429485)) (node (lf 44535120453641) (lf 13154803780) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 882790193923571726) (lf 139104396091621) (lf 139104396091621)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 117660831580246) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 6862999529118679597084) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255893) (lf 1062970465587003443) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 129755660517446) (lf 991351) (lf 991351))) (node (node (lf 31338296188937) (lf 1144021519011135528) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622745) (lf 9298185929530488422446) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 8191147077034557440008) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841345) (lf 8117459193125526880288) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365609119) (lf 1144024269602144328) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862583857) (lf 16577036300) (lf 70922862583857) (lf 70922862583857)) (node (lf 16711999717) (lf 7231916387398939181068) (lf 16711999717) (lf 16711999717)) (node (lf 3211569) (lf 1071978764487606352) (lf 3211569) (lf 3211569))) (node (node (lf 1384489) (lf 900818891184865332) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 15972810803) (lf 876611) (lf 876611)) (node (lf 1648386740300103782) (lf 999895880608120846) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3211615))) (node (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8855301943827497320616) (lf 1080958479172468766) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711753881) (lf 8707493781512778776584) (lf 16711753881) (lf 16711753881)) (node (lf 8523849851) (lf 15838740588) (lf 8523849851) (lf 8523849851))) (node (node (lf 17044376608787) (lf 900827139535339566) (lf 17044376608787) (lf 17044376608787)) (node (lf 16845856923) (lf 9298276008120105762874) (lf 16845856923) (lf 16845856923)) (node (lf 140202699514015) (lf 74775381278728) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227913) (lf 8191237171017337569328) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 126458871177318) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 990890333708189708) (lf 581699) (lf 581699)) (node (lf 1117024664420122792) (lf 8117459182130410602508) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440955)) (node (node (lf 12550791341) (lf 16107962512) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 882803943993278496) (lf 13758931085) (lf 13758931085)) (node (lf 8855513644349823500462) (lf 130849266335758) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 128655344124076) (lf 136355549151352) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972615) (lf 1062937480237834272) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 120954869743630) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221195) (lf 131954482806808) (lf 221195) (lf 221195)) (node (lf 434227) (lf 6862999530218191224862) (lf 434227) (lf 434227)) (node (lf 1117015867253129368) (lf 720650709317566472) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833435) (lf 8117360110635189665818) (lf 8523833435) (lf 8523833435))) (node (node (lf 85232590831888008332066826) (lf 131954482987054) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550840477) (lf 1144037464077221960) (lf 12550840477) (lf 12550840477)) (node (lf 9371954918370892693662) (lf 8707863076682223829000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260685) (lf 8191246178216592326704) (lf 3260685) (lf 3260685))) (node (node (lf 123705863954577) (lf 138553499082876) (lf 123705863954577) (lf 123705863954577)) (node (lf 1728707) (lf 1112511163147206668) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 990868890010124300) (lf 1925227) (lf 1925227)) (lf 3375425))) (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1008908581313396760) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 891820486345408580) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 96767761055776) (lf 2056419) (lf 2056419))) (node (node (lf 1215997190170861578) (lf 1116999920441557020) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1515699) (lf 1026943871617892392) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 120955406614536) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 891797397205205018) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1279072873855819788) (lf 878307492936286266) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1135012671697354924) (lf 806221308240166920) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 7315693667) (lf 84671790792716) (lf 7315693667) (lf 7315693667)) (node (lf 3490073) (lf 891820486949388356) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 107764152565774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 10737680398) (lf 1941613) (lf 1941613)) (lf 3162443))) (node (node (node (lf 1105927) (lf 107212585435160) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 6862945485923151052828) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 1112519963132674118) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 11812208688) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910035) (lf 878304193193394216) (lf 1677910035) (lf 1677910035)) (node (lf 4362543157) (lf 131956429127724) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 7305631303900850290696) (lf 139103322218709) (lf 139103322218709)) (node (lf 69827243663455) (lf 8117360113933724549152) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 34636831121423) (lf 1116999922857476160) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575599) (lf 891787497708085256) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219110) (lf 8191048000041778364428) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195173) (lf 8707854103567829532742) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599370584068) (lf 900814493138354220) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 13490512069) (lf 1466448) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167116) (lf 882793492458504206) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408215))) (node (node (node (lf 9740205143286557491204) (lf 16107307075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 8486340029205837201436) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255833) (lf 130853897240686) (lf 15101255833) (lf 15101255833)) (node (lf 2089207) (lf 15838576720) (lf 2089207) (lf 2089207))) (node (node (lf 10330428900450345598984) (lf 123156845395979) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416524441) (lf 1080973873811882036) (lf 12416524441) (lf 12416524441)) (node (lf 1576329145188302878) (lf 8781532959386884407304) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 1729453183732744256) (lf 999887084515360800) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 999903581619609750) (lf 131955624009812) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11806492703664705568800) (lf 792710503654096908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16711999657) (lf 8707655913298387664908) (lf 16711999657) (lf 16711999657)) (node (lf 3424565) (lf 8781650099156684619868) (lf 3424565) (lf 3424565))) (node (node (lf 3825541129) (lf 131953878761530) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 891811142845382682) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 990899676335603726) (lf 140203907735783) (lf 140203907735783)) (lf 3309923)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 3288702989) (lf 6198808653873847435288) (lf 3288702989) (lf 3288702989)) (node (lf 22549241928) (lf 882802288551682096) (lf 22549241928) (lf 22549241928)) (node (lf 1007733) (lf 129750962896910) (lf 1007733) (lf 1007733))) (node (node (lf 1206988891270258698) (lf 878288799225069596) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482931) (lf 9150422816960100646942) (lf 1482931) (lf 1482931)) (node (lf 6241869907) (lf 74772159512584) (lf 6241869907) (lf 6241869907)) (node (lf 16980599003) (lf 7305793443383040573466) (lf 16980599003) (lf 16980599003))) (node (node (lf 120409073885339) (lf 878304193998700596) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980074653) (lf 1144046260170244168) (lf 16980074653) (lf 16980074653)) (node (lf 15101321377) (lf 9395355660) (lf 15101321377) (lf 15101321377)) (node (lf 3211535) (lf 999895880608383024) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893777) (lf 1117018065000661092) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868501719538221060) (lf 1112519959240359948) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960547) (lf 76974404534284) (lf 7449960547) (lf 7449960547)) (lf 3178821))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1080973871932833816) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287651155091538) (lf 999906875724562483) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9224480056518695862450) (lf 120957017227296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 97317584773261) (lf 878300893987373086) (lf 97317584773261) (lf 97317584773261)) (node (lf 2023609) (lf 1080962878158569516) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 9127854088) (lf 14698569883) (lf 14698569883)) (node (lf 16980599021) (lf 1071941381092147226) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361549) (lf 1026927929907249210) (lf 10537361549) (lf 10537361549)) (node (lf 1135012671294636188) (lf 135798812950536) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7315693637) (lf 108861046964236) (lf 7315693637) (lf 7315693637)) (node (lf 3277083) (lf 8191345268403510935620) (lf 3277083) (lf 3277083))) (node (node (lf 6778331171) (lf 900805697045331996) (lf 6778331171) (lf 6778331171)) (node (lf 7896134315035445444742) (lf 10335182874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 655374) (lf 68726792429613) (lf 68726792429613)) (lf 3342667))) (node (node (node (lf 1543626759) (lf 107213927612460) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 1080958479038251036) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 120958292295760) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 122058944790596) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838725143) (lf 963877533915988008) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 9298185928430976794668) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344076) (lf 8707583853505326350344) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140203773386943) (lf 7305793446681575456800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52231030431759) (lf 963880284506996808) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 1112510063367127048) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 6493974566855176880140) (lf 15504007367) (lf 15504007367)) (node (lf 3375401) (lf 8781650087062056714310) (lf 3375401) (lf 3375401))) (node (node (lf 6912548903) (lf 1026915282704957484) (lf 6912548903) (lf 6912548903)) (node (lf 13490512009) (lf 14765416540) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 1062937480237678606) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 139651064135806) (lf 84122371432583) (lf 84122371432583)) (node (lf 132504104607917) (lf 8486466129995403804700) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950549) (lf 5903588682303826657288) (lf 16711950549) (lf 16711950549)) (node (lf 1693423836756623476) (lf 129757136912476) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268893321) (lf 131952938606636) (lf 10268893321) (lf 10268893321)) (node (lf 1414197357364863026) (lf 8412616119798322495546) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123710025162911) (lf 8191246156226359771144) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326211) (lf 8707863089876363362336) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749209) (lf 123159665205334) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526449) (lf 1112496869495832588) (lf 12953526449) (lf 12953526449)) (node (lf 16711983305) (lf 882782498147827724) (lf 16711983305) (lf 16711983305)) (lf 3408183)) (node (node (lf 11879653543) (lf 131954818285640) (lf 11879653543) (lf 11879653543)) (node (lf 1925327) (lf 1112510064575086618) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 107760730013710) (lf 140203907735727) (lf 140203907735727)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 1450157) (lf 7895909108658213191704) (lf 1450157) (lf 1450157)) (node (lf 22549241928) (lf 891809491229130800) (lf 22549241928) (lf 22549241928)) (node (lf 679987) (lf 107762474844186) (lf 679987) (lf 679987))) (node (node (lf 774704907479523460) (lf 878304192388087836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 1135030262003892254) (lf 1482805) (lf 1482805)) (node (lf 8255168603) (lf 1071931485486956552) (lf 8255168603) (lf 8255168603)) (node (lf 17114816699) (lf 8707745992987516633114) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983818403986) (lf 963877534721294388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953428125) (lf 9150621006130030886998) (lf 12953428125) (lf 12953428125)) (node (lf 7181475939) (lf 882782497342078988) (lf 7181475939) (lf 7181475939)) (node (lf 3326223) (lf 8781641067768174051376) (lf 3326223) (lf 3326223))) (node (node (lf 123705863905425) (lf 1117019164512288870) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 417806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726115) (lf 990868892426141708) (lf 15906726115) (lf 15906726115)) (lf 3342661))) (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (node (lf 61027123585039) (lf 1135030261601239064) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 135802840416324) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 10738466848) (lf 8121131093) (lf 8121131093))) (node (node (lf 96767761850508) (lf 123158389833758) (lf 96767761850508) (lf 96767761850508)) (node (lf 1564839) (lf 1008916279237083180) (lf 1564839) (lf 1564839)) (node (lf 51133398294557) (lf 7305604282303086018568) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 8781641055673546145818) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506840682637) (lf 1144021520219095098) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592287) (lf 806229004821676040) (lf 4362592287) (lf 4362592287)) (node (lf 15369789637) (lf 129751768203276) (lf 15369789637) (lf 15369789637)) (node (lf 3408159) (lf 8781650085962545086532) (lf 3408159) (lf 3408159))) (node (node (lf 6778363945) (lf 1134992877669023772) (lf 6778363945) (lf 6778363945)) (node (lf 1646665) (lf 12013928496) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 15972810766) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260753))) (node (node (node (lf 11208302727) (lf 107215269789760) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 6641611578635998052380) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430036119) (lf 130853897093200) (lf 14430036119) (lf 14430036119)) (node (lf 16443547829) (lf 13288210502) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 131954482937896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 9371846805035894243374) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 7305703361494888349704) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148553160883421374) (lf 8781532972581023940640) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014166282395) (lf 131954818703432) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 9395658764) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 8707583855704349605900) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440943) (lf 999920069864292432) (lf 3440943) (lf 3440943))) (node (node (lf 11745419427) (lf 1144008873016803372) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 15839158380) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 891809487940616206) (lf 61030076833839) (lf 61030076833839)) (lf 3277149))) (node (node (node (lf 110512261177481) (lf 878297595049787416) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030800529) (lf 8486258965512056012830) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950537) (lf 630578719991365640) (lf 16711950537) (lf 16711950537)) (node (lf 2040053) (lf 130856782774366) (lf 2040053) (lf 2040053))) (node (node (lf 12416393353) (lf 1144021519279570988) (lf 12416393353) (lf 12416393353)) (node (lf 1532059) (lf 1117015865373425722) (lf 1532059) (lf 1532059)) (node (lf 140202699612319) (lf 999873890375827464) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 7305793455477668479024) (lf 3383707) (lf 3383707))) (node (node (lf 1297071879269629976) (lf 1135024766928781398) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 869299194036617376) (lf 1112497969007476748) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16174882985) (lf 8781532961585907662860) (lf 16174882985) (lf 16174882985)) (lf 3522871)) (node (node (lf 11879653513) (lf 1135023663994601556) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173398220994) (lf 792721503333777440) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773255855) (lf 1071965570347876366) (lf 140203773255855) (lf 140203773255855)) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 1941677) (lf 1008893188150378520) (lf 1941677) (lf 1941677)) (node (lf 6107586579) (lf 990888683031461936) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 122056126218266) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 963877533110681628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 466983) (lf 7379508369780556333096) (lf 466983) (lf 466983)) (node (lf 104576584825608357357961242) (lf 96766150443016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889607277) (lf 8117459189826991996954) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51129505521691) (lf 131954483036212) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980025517) (lf 138554573062268) (lf 16980025517) (lf 16980025517)) (node (lf 15772475619) (lf 999876089398542348) (lf 15772475619) (lf 15772475619)) (node (lf 3375385) (lf 8117459212916736180292) (lf 3375385) (lf 3375385))) (node (node (lf 8265006124671624773784) (lf 138554572824700) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 84665818103822) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 8781713105571002810380) (lf 16846282987) (lf 16846282987)) (lf 3408201))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 12819243183) (lf 6862900449926877265948) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206597) (lf 999907980940656710) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 120958090969136) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 1135014319085289502) (lf 1812127763) (lf 1812127763)) (node (lf 2023591) (lf 1008922876306948140) (lf 2023591) (lf 2023591)) (node (lf 1567320846287716380) (lf 8707556831907562078216) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70927023825007) (lf 1062934183045595162) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1302559) (lf 123158390112320) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1112485874110955528) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 7231817308207136849932) (lf 16443547845) (lf 16443547845)) (node (lf 3178785) (lf 999907975236288582) (lf 3178785) (lf 3178785))) (node (node (lf 6778429445) (lf 774711504548495400) (lf 6778429445) (lf 6778429445)) (node (lf 44535120437257) (lf 16577495108) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 891797393312530446) (lf 132507057823917) (lf 132507057823917)) (lf 3391829))) (node (node (node (lf 891803995751907463) (lf 15033983120) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 132503030849709) (lf 7379508363183486566428) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868629) (lf 1062970466325332060) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 130855172161606) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345598984) (lf 878300894926897196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 1144046258425413678) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 7305793433487435923464) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808577) (lf 8707755003485306273824) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771900802187414) (lf 963886881576763476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 70922862583841) (lf 806229005090111500) (lf 70922862583841) (lf 70922862583841)) (node (lf 15504023721) (lf 7305703363693911605260) (lf 15504023721) (lf 15504023721)) (node (lf 3309873) (lf 122054381387856) (lf 3309873) (lf 3309873))) (node (node (lf 3288670247) (lf 123157383086132) (lf 3288670247) (lf 3288670247)) (node (lf 876635) (lf 1466496) (lf 876635) (lf 876635)) (node (lf 1648378493627318318) (lf 1062946276330831886) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3277151))) (node (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8855234388183685070992) (lf 9297933719155262193694) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253227720) (lf 8781280757807751200776) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615723) (lf 15972958318) (lf 8389615723) (lf 8389615723))) (node (node (lf 32437673631771) (lf 954870335063883822) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953542837) (lf 1080973874617188416) (lf 12953542837) (lf 12953542837)) (node (lf 9371954918371161194702) (lf 8191345235418162102280) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 8707746005082144538672) (lf 3326217) (lf 3326217))) (node (node (lf 88521357598865) (lf 16107962379) (lf 88521357598865) (lf 88521357598865)) (node (lf 680003) (lf 1112510063635562508) (lf 680003) (lf 680003)) (node (lf 1080990369708572840) (lf 8191246158425383026700) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473723)) (node (node (lf 12550774947) (lf 138553498665084) (lf 12550774947) (lf 12550774947)) (node (lf 15906611405) (lf 882793495881351200) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 8590589966) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p34706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a377c6ef00351ba6374801a9f0702147c150b380860e62819c38320653efe3338fbe9f6b199c7da43b5870a0ed21d6c38507591b4633386d0944b0b4c51246d98cce1b62369c6670da510961c38424872f0e0c1cb46d78cce1b5a7b7c6691edd1566334855887670e141d943af870a0eba290c3890a410e561c18394873b0e0c1ce439b87060e6a1ccc38307313e162048f8488b719ac22d4b178cba2c5a7b8c3831ee1203621384d08fbf20343ef41ff805607fc08b50b18f221bea857c51120b542b620483f6a0d31294834505b87f2416a855c4071ff9203e3f0880ea15314dc29f862ea14f1b042f0437586ea426a852c0b1211f0f6484746ed807a085429786eca137015484d50a386da090c14150a18a8a15fa84fc0af080204dc84ec2190139425e0559096a137015c1614fb987f202bc7dc4757854a1dc441287570475426620584a10a1a14027d8cfb10b65425e2008137212b010404c5093877200f484984128dff1e1437f4fbb825a3eea849c7b30e06022a848c3bd0825423e079808183ee01fe03f801d010142362d082410409422e02690449f170a9430c8f8b0edd41a6251862e83f307e41614777854a1e343bb472d905e1cb27f3c5a320d11f567f387d4a11316142c1851d0ab1404e1c183f907ae010c80950878df61c0e4178702a10b0e1c1fb50558bde4152841c6950da942062d2862e8fe720943f9507f8b42081a3b0c7850ec141f6210862e902f205c30c473b8fca1cea83ad0750c5d41ee82c87b28fff1ffc41787b2a0f3109c26b406d87060fe4829406b80da000403550778e8605e23e4c8250f9141d61c485a307ed41ce2d290718b4618ba817c4a1205d1d163c28744a0df0fdc836c59f0b3a18ba7efc38300860f541cc47bf9fbe1efa835c4ad022941a60d5820aa0cf1b3c28250658d22082a831c3890c5d418600f8116a0bf0fd4105505d895a0462385c7850e15416e21c84d08e8720343a15059905e1f5282bc5a10bfd41562d0820b005e0fda829c5a107ed41460678feea09f1684105504d806a0232825c75f0f71412633586670a11411e335866709fd411601a8068a0870bdc08a472f901a1cba820c04300f940fe02c83cb076140ee81d808ca07b0a541498030a0773de42da50398aa20f241d8475f8fc21d7a81bc403013d3e861ff8fa09ed7073c7b548058fc22012283c3fd013d140e28383ed0a0540d61f783f50a0117b62f685e507ed3f5e33383511fad1b5633386d4a067010c1ea839a8e1b1c3441686f8a0630ab41548168a05f143426a47af8f5e0f82816c7910f6540ae01e9029811a409e20890258e161e143dd46fd903a1bf2811c70f204320bc3ff501f8aea121a178c28901fe0bc280ec28905e1406e24c814b020d406615c8376a02f403c04650158e1e1e464178790a02710e41cb50118e561c02807c70b0f0a1e5a806c7db105a1ec2805c6611ed51d9e41287668ef320ec3bc50098242385a658c12119613f6e7ed829a8ecb38a4696811d1c2d1bc637887650535401e29a862ea00b033c20c844a9fd33fa414d50038cce13b436a82b908b540067f0829a9fff03cc03c476b85120cf407f865d05b203243b54ffd88a614027fdc0f3033d3fe6219862e9fef0d542fe4fef8cba18dc7ba86730f8b3fbc3e24faf8ca60a723b5c151054a3ebc39c46f58dea1daa14dc28705353fd6333868b0da13fce41a87be9fe33fb4072476d854a19cc3b68fef9076207a7f5c2d70cba3faa3a8c8130ea1208e41288229fdb1bcc4144feb83d619cc3a88813104d3fa67ec882082cb0d5c0af416182c20ae40b24fe7905e1d027f2c34b06ed1c8e1b2872301cd3f8e3e587f590261fd27f0cfdb01c53f7e41a8720902b1c7c07146f78dee205430c4fdd9f821c7a7edc7211fb320d43b24fd78d2e1b527eac6f70eda0a923f7c83b0fdd3e1e071878b854a3e1c38f47238e4620943c54fd38246384a392c2d503d6039c3a888130e493f4632b829c8f0f1e1c1b24fcf87b23f36079807c96930ee45a447278242047471746f38de61c9a7e5c2910cce1a5c317429d851e0a727e4ceff0d4a3bea7e3c33b1f8b1a0c1774fc387b201ea7e0c83b0f893efe34586d29f7b31dc63983b918e93eee25381129f7304dc7dbc04501313ed61a586d49f67114c1d74fb190021e4e40e8792889b198c2264f71808a3dc27d7c8250ee10ec61c283b09f5b01141fe809a8eb3204c3ac4fab8076083c046875d84aa1c0c417875c9f5309042fe46ed811a1c14376879307213e9e38387d7901a1f5a7d2c37b0a5e00fc1c84fa3884618ba7d0c59b07ed3e7e11085ca8e971f843a54f9d895218ba7cdc23301493e6625683f68e9300ec3a4808d810602327cbc03f03ca0eec7cac04d00d1029604280a49f27009c0108f9183ee01ea7c7c2e306ed3e3622486190f8e3e2e41a88168f3320b43cc4f89854a1d8c7c3c83b0ed93e1601780270aa20ec27c1c05301493e061ab868b1ee53dfe3808f7d905a1c32075c0eb05851cae416872a9ef71cb4417870e9ef320143f087088e9307143828367903a1d22151c2a105460d9a7bbc33305df0a241774f75883211227b9c66709e61b527b8c3fd073117d633385f51edf07642ac41ef83ea07bc1614b178cc2198c58b4f6d86660cd456a4f6b8a2a151a337c65d0cdd289616382d11449) (ReplayFast.packedGroup 6 0x1e441c851cb8956472a8fcc8050ee547de25583f6a3eb00fc2978392a3e7014c05151f188ae0eba8f6c491091e00e41dd83a700ce032c8f651ef8ef20bba8f6c38f07220e9c1d4842b0a2a3e3288dc3d7223547ae2728443075d41be204906ea3d308cc05351e780b20e141e787e4a37b01048de51e5880204c404c51e38d4a130a8f0c2cd0ce1477e054822b040d147e28f83b4a3bb00748eb51db89aa1344328868d0c5d47661e6881ca3af0e141e687e486a31a5c1a886d2a32704648c98508a3ab02b48e9c2270135150625884af0a7314e42a0862ea3a340840fc51cf81e246148e6c7170fb1472e2d283f6a393177c8e3c80f0e2947160a08ffca38710e41e38396a383086404f51bf808a0ff48dec0ad2377086404d51b9808a0ff421c83d3072d46de29781f8a36b142c26751a387fe172a0fcc5890b6503de0f881f881df03dc07782c2a1ab124c8d1872b21a946ce2508fa0a3630e344a051af8a1613428d6c13f0a1146ae37d870320cd46a6385808c88b3116421251a781b205ca8d2c7830c31468e0a18499020d46861ac827ca33f1064224842f1fe61f1a8cec60b016d466e3bb87cf08921e9c24784bca333124c0a090f9020d465e7ea874f03d546568368f98a3270bec17e86d2a32317fc2ad8602a31f03748c6c7770f9d44c61c29130a31704fc05151898a7a0e528c3c05d058546160a480a2a307166c10d91818c16172a8bfc44f084945f60298141023a45ee0518f7f011545e60248066a01f403c04551778b423e628bac2050412074c8b9c34d049145ae201916aa2e314f47b8516f808202ac04c516d8aa215fa8b5c221013d45a6110809ca2cf100c0578227013945962aa83b2a2c7083c0465161835614828afc443084e12128aed1511f0502060588080a2b708f410251598296029a8abcfd522ab1c7c0735153811a403e8078390a2a31c3c8a7c703011945362cc914b8b2e18ba8a4c3a9045615142fe51478d3a12ea8a2c70b0f5d450e2cc859722114506834862f0b320fda89fc523072144f63ba87dca2770e0c1fd83f6a27312c417e8116a26f077403451358436172a899c22b200b16542048605200944c62ca90aca24b083c0f29125211544be10781e5209a421c822512d8b36086c102512b895e18ba842c6b30d5a41a4842862ea2530ffc29d853520d2135426886ad1ff1449e1078f97224b421c82651238296028a890c403008202ac88fc22101352076204881ca23b086c0fb860b04fd446e1fd853d216544667bf8f82a22f166c88ac21b220143f602190fca2271c3c381808ea2230d4434b86d8a00f14ec803510f87c60fbc2e5510d8fea1dba397c5950c0e172a1f0c72f07c1442e2ca86050b95442621a843d0c5d042e249810a81e3123425e40eb81e203aa883c70b01153ffe1db8ffea20b115c06b510387f615042e78651073944061fd860b0a7a172a87fc3b7076143f61e5805900f143ee7be80a2a1f31cbc38980a2a1ef144426a50f58d4a16e2879c0af043243c40108096a1e3086484650ef9fae180a876c551075943ae1cc839721d310d432a85370c5d3e662058f98a1cf08ac05250e587aa0e5a871c523084e0e72870c0590061437e35285b4a1bb11841d750db88a60eb286cc6ef0f5d42c68588390a1af03cc03f50d58fa612f2869c0af21a13ede1fe8fb6a1a308647d650cf80923e6a866c7e10fe1432e301850321931514863c4430755431624687aea187124c084483f8f0620fa860c3df097d42fe0108204a17b203c2ef50b78e56124c85b8106a177109c25e50b98e56124c08590b7802e1dc285ac3d700fd0dd61b68374a0cf00d404550398b42406e20490058aa217f27fec04901453ece109904c9eeb01240524f6b801a0432420c55303b520ee0468001014920d61198f829067052c3f6882f801a028a416c58904661782412c3cd076120762a883b0903707b40f982c29033012440bc7011efa0292409c40709423ff23b5c16d0ed51bb61bd86ec9013102c83347fb8cc640123f6c08720351fae3308f6a8fcb101c7d945498cc215222a5c6610a95151e3308546871f0dec1c7439386f60e4a1c8c37b07210bb614482ec8893198c22447a78cc63dd233ac65d0ce919c632e86708ce71974339444b8cc6112a365c65f0d951b2632f86c887570df41d5410d810e0432085c087021504260438108874b0df41d243a986fa0ea2083c087020d029e04280a68153021405440a3810a028a1d3c37d074d022e041808a811f020c0474091810602423c6c40920711c6e3c6871a8f071e343c147538f1a1d4a39ec78d0e791ca63c687288f0b20943d3471d904a1c72377c7850ddd1d363c2874c8e631e1439847178f0a1c5a3bac82f0ee9006e417801a8e8f20bc3a347cd8fca1f323e0c7e50f811e8e3f287a28e671f9439947e790261fb23d0c8130f411f8641a88168dd720d437547db906a20ca3e8c8350fd51dee41a877a818320ec060473590761cd228dc7e10a351eb63f088408f3720743cd4771905a1dc2374c82d0dd11eae41688088f5320b43ed4619903618623d3c8190c31164e3fd85928a371f9c28d449f8fa2127a1f0c7ab07c11dd63d483e08ee71eb41f047718f4e0f82152c77505491dbe3b982a48e3b1dc415247198ede0a92060c71901811c6e38e80c08dd71c6c060401b8dd6)) (q (ReplayFast.packedGroup 6 0x4e762658324a737018c0f553998c7e0a6a9cbc3550dad4e5687d9066a72719c435487db10414e4620a87b30f621dd47be801101454e3e9129158a71b14340cf538b89ae148c2138392a35700d402491ab00d14e26291900ea70f013c028871ca70b1ae42e6538390be00c29c0c1d904914d469a884e4a6ff1c5c3f1475b814e1d6c12b537d8246023a9bdc255059e095a9bcc21d25c94dde098809ea6eb00ec8b15373894e49ea9b8c6b70c5d410e253813320854bc69788532a6df2084339536da19e08cc9b4536ba1de413a9b4c75b04a94d9e10e809ea6cb0fcc30153638bde183237fc04d077a1bfc84853618c861bc286dc40721b54d569aa80a4a6bf114c985519388a612b40129192a1af02c486b535d80b201ea9adc44307694d661f48208a0f741ec25f5223a446103a9abc04f028a028a9aac715101e17829a9c05907614d463f1871701454d3e101934d8056045a9a5c04908261bfe37f8068a6930ef484886ff21154d1e249814102114d1608c802b04054d0e09a8223012d4d06200813121294cfe0a081750e7e3df40534107801a041a0aac0c302aa044a99ec21d026a025a920c3e724814cee021839aa6730a2419e8776a66f073c99ac5150a914cce0a4922ea663051c7fe532f85ee081a41ec59507fe495484183f68d9720f4365514980a63df43cc9149014945a62019168a65b124c08f8106a1cb01041fe90e4a6571ffc2d9532980720efc1c75327807a0e3a992c3d3087226c28f5c48d0f523df48c28149008e47aa991c7991efa014c1d380a308864a82990c2f7041116ee1ff83f50b76135a98fc04d07514c7634e85b0a637084c046480d8236203283cc69d20f1441e25f91070fb14c661c283c70fc94c5e8f38e5681d3033c3d340e181d20a8407052c38056030c9618166a62b00d4982516580ba45928c3c05b230d4c4e1fe8396a6230d5c08c523d826248f2173c07305ce03e2987c8330e014c364158672a617128420384fea6130efc02487010e0a3df437e80a5014601a496b80c90682073416a8f86a60f01141ce530580924c0e91a8066a603028c97fd22508294bf602683bb00cd4bee20c842ea15b0e1485652f980923ff438692d6a5ef14547c551ad8d7a46b297ac11d24f94bce067919ea1db102487652f18ce61f4441052ef878e0e52976c3bf08214bae0a58ffc93630fe41ca49af935e26c41c689b493f727b44fa838d13f54ba627992e786ae1b5a972c4010276027a971c65d05b2032438e522f809248bc03452e1a5be028c5a952df96be2e0c0a58b52a5bb04e419552db81a205a296cc21d065d4b5e1df803900cd4b5601e808ca5a714dc2a69160a5a31ec420952cf8f621052419c72b1efa20ca966c7b308254b2e341833d23de207a964c53520d1403e01e900ea58f0fd41f686690cce180a962c65905394b0e1a9834f209d4b0621d9068a57f40b420951e18c72478295ec3f507da4aee33486670bf14ae6029804919ad4ade01b92b5809201a2959c3f507ce027c958c02104114abe02d83b0a55b3df47c147eda2b23dec3f652aba13601f2954c01f003a035a953c5890ee143ee02490fb0e014a96291839aa54704ac94352a1827e140294fc2d501c54a764178106a53701040558078a5330824102834d048a0b0a94bc48d0ee94a5622f83ae89b3014c1d444d389a60f9c26c52898e063df4944808aa52700f491b51d580824752948c6c109cd427609d909c874f014c1d3528f84424a362cd8208a517409420a52898002028a943c3e907ce0bdc942c117250700ac1045281809a0e9a93fc12124fb00f40454201803a0094253813107ee045c100809ea4f70bdc08b51d5880647522e8c6350cdd17262e483e90ba11a3e0318fea8c27032c16580e30e3e1c847e08fd90892184c14d41d7806240f40eb82c28d1b1a3434783f6a4f30f4402c881ca4ef0ee42085275880204dc26852738d161aea938c6390ce549be344901ca4db18f425c86a8a4d718f4168829aa4d33b443528ed4a4cf01641d7846700f13efe1aa85ef1f7d49962f386d6a4c717b436952618192038a39ac7350e3d497e2d48770a4bb104c91280a4a4b716542e652598d161b5285ec0850296126485e80a2a4af02bc04e52558942102c1fb52538076085404652518002022a927c48d09c549363cd9090a433048c90c8416a29710948a5524b8b0e1a742e652498ee21ff42da52478fe61f242a38615089149161f79243a06a13fc1ab86d2a3db013424691eca4830fd42e5523f825a48f625384d0a477409c91cc035246f048c04552358dfe10428b3c13722cd48ce253811681db03d407682c2a463115406b522fa1f61be2916c7d7097548ae332857ca29717442e5868d229548a629e910aa44f43ec3d852258e2e1eea911c7710f6148863d88f7d1ff9487e0a080a28e9b1d3440346ff8dfe1eea90ec01b24371bac38c479b8f361ed290cd0250115485e3dc8412a42b00d42d992139ef20232908c4930ee946368c684488eb73df43ad520f8292029a837c38520dd48367be91f2a417009403e5209895a059a903c5950bfd42f638b87aea02b00e41dd8ffd202a0e423b9d0bd0ee547f61dd803923f944f689e84e4a407084490152058a7a0f4c7b8511f8806447a901c58923f246da900c1dd04fd47fe37f8068a3fb3e5c29790b0a3f7) (ReplayFast.packedGroup 6 0x12eaa18d431082552d607684870cf2461aa46c511291952ce1ef84baa96304fca15544d8a5e51347d2516d879a45b2a57d04d210e45e28a9c52322a552b60ac812b05ee41aa909c03d242552a6a5481a4a957461c3f254a981a20682a53d12b02315296213940ea6bb0f449ae54a3a14a323aa50d4a1045609f40ee934aa943012492e4fa9881215447d4480d8e061e444064ff988763fe2a4fc123293b1a9425f549b8cbe19842ee508184163f9c84053cb83ca4f2c9ba542b825a50aa845c3bb211552661b18178a92f07e4734549585b219caa49c591092e1dc2a48c4a702314aa622a92a8a91f193c2a1475d8eba4c6aa46c13909a51efe06580e30f7e4beaa45c2db05855226813931aa90f1c0c9ba548585220a4c82754838cf2121aa40c20d205151fe95e9048a8fb04ac1fa81148ee716243b9547b8cd6199c281547981ee03ac03f54778fd61fdc37980e2a8eb1f3c39480e2a8e741b47fb54718cf20b0aa37c5a126d551b63328486a8d71a7426954698b121dd27c6c42b08523e32a33c7cd089151961a586d6a88b0f34a225463845617eaa30c7b52121517e3c987b524ed5176227862ea8b70fa4102544f810e513a2dac5890b6951668308c9aa74f4e9c3fa8826a8af1f843f887eaa8ab1fbc40f8672a8a71e4499454518d7a180aa27c493254d51363ca944b900a16e27d8c52f1f6151261b18176a88f001499654458c1a27ba866d04b04a93e2e3408f8a8a4b149486654438b125062a20c0d105854f6e1ec93daa87f4afc7d24fb18b123ec2a1cc493287150f62978860a8770eec72b52498b124922a1cc11f09794dde2009376908306a4420520386f6480aa1bc36302e950d6043849328671054a18d2a70f6150be2858401094204ec26852b3882a42dc3d84367877e328a009c36700260712830c21d05ee04bc94392b320c2027aa16c77b0e3150ae2538114a27b123489e5419810e5062a14c2f70655509e29782110b65509681091b6a5833f4c26886b720d13f4e26a92c109a51c9e3938fd31c39508e1f383f50b9950861ff85c90b76173aa0fc493091a32f289ac59b2269507633483b4a83708949c2514187fe4502078c12301e1506624c8770a82f124c2468eaaa82b12640a18108a827130c1c68410a8230a541488116a25712c4895540fa57e0e3aa00c59b280150360158110a8170f9c5cbc3f50b9d02860508b96a8134a2c045540787c60fbc2e754058866135aa01c66b01aa0b0a915c669245540be1ff86b9027240ba9ffc03d07724fe29dcd3b90f614f7e9459292a1d70f4c8755199823e466285cc087217142de04390b68bef3fd42fb52c3a5860582100c401040149861659260a4cf0f3c93350d5823e43529a3c11f268d4d0e31a867281830a34060451b8702146a38dc28d0e351bae14686eaa627087c9ef52d3815e4d0a2d1c5a325a54276200909ca4e30b34938526f867e49ba8bfc4a922fd3ec67d88390a60f011498952c587fa4c1a8b0c5a322c13dee16e92c4821b3dec08653f9a05a104a9c2c3ff27094fde0588373050940b68168390a367101c1c291b2a7eb129c09684d4a7e7055c82153a3894e109c28884d0a2c70d8c12b4bcd868e0922050c03d01422f54297821527464fe20e3c523230102862cd80a1179a0ffc01e86b9043e17342e785230c162ed48b1820f0e121d2c0e353eb8c162f4e1ff86b90b3617325e0c48d09c92ebe2c485de8bb3176427340a1a7ea2f048f38bc527ee2f7401e837b010a4fcc5e98baf27d602849ff8587082a1ecc3d887031efa023493e80a7041a046c09f940185ee4a0c08853ff86f64ff694b93918f661052050c48d010a02849c893fb891a176420a900d09cd4fae042828d05161ba49674bc1978a4fac5e053f9842a071a9fbcbc527d64fd493c8bc08fcb0e143f253eb807a0dec042828d0516014c1dc93eaa7eb2f14598803d06f60214146828b00921ba43d892eca7e7048493f901102154fc6120932e82170a34144810a9fef3fdc2fc53ef84564cba993c69d0b71071e14582870076071a406d327101a49f29f6c37b010a0a341458049077e00e49f5c4130dde1eea283c0450a0d42ce1e590b2a7d30ff47ef4539894a14e29f3c04d25ad4f961de931ea36f08448db51b5894246d29f1c4a70266135a9f0c21705e608fc10153df8b360bcc10350c78a8a431c28053dd84663eaa9edc0ef00f94f6610993d7882a40949be4f9180860f5c7c853d590461df29e9c02f04094f4620383f6a79f0ee47d253cd84563dd29e5d08700d54f261ff84d0a347166c8d153c788a60f3487653c580924612418c48d097d1aa637b88310d51418e1c39062a6574cac84853c3806e4f060f286fea77f416481084bd07be16ca9ded1490df1480611592009f5316843048fa8a77711741d653b986fa1b22857c4a7025a42ba9dbc53d26494ed61fd83c723114ece2cd8204a763010c1e58396a3870fe48e15221a442105a91ec40124794ebe0f2934aa75b08341025351808a10e498951ff829212349a8483f88a612023cbd1ff0f2d1b2624687708123083c0484601867e1a24177883f0d9117ee30083ef0bf54eae22a85008bef1b5c7eb834b065517ce2f985f707ed4ea634186a88c87190c14d53a78c6a19c616b8670a74b03540b453a38e961c2404653a18ef23f129cfc7790ec5))) (q (q (ReplayFast.packedGroup 6 0xa4459b80492afb02941158223040555ee15982b1054e0ad45eb50d1808243840568be724ee43445f15579880246f2abbc047260155d60a09573a5fe3ff2ab8c14105260a4410b8203045655be97f80a6a41b55b45db4b5f827e0a4414a8b5316be052408c84ad1705482615882b505220a54088920928213166906870097db461409f8291052a2fb482e8c58aadb0a4c148821b251955ae115904eaad30efc7d74b49877e2d22ab3c3d3260d55962898480a1c30a4c14a838521c1558e02c9520aac318fc9d4555f894e5042aaec53b2281556e08e8e9eaab308549298f799ef207e2959c11f2565002e0058011254d555e39f8172aaab1ff43e985b3097a148c213839aa63b0fe421c91b5263a26c2aa9c4d508ba135aaa8c6570c5d553e3608d96aa9b085c9a7514f88a2453a7d3cfa70985552e2da88050f724242aa4c0352a65551ea2787b0893f1ddc24f52c98a764b22aa2c3b90dd94cae2c4932aaa8712d42da43e189320f84a0a523d884e48f2aa0c3d32a7f109c983553d8cc24c7a8a7c0c5229d490e1f7850b089e490aa9dc0c522fd54e602683b90f661ec43da87910f321bf41c893e500d2148c2a281dd0af954de1dc902aa63b148c98e5101a312450c8805475a8ea1122a9ac3d30afd14e62518538aa670ef481450bf872a0e6c1f490bea277166c89d553185ee4cbc10183e90b4a0084875552f8a464c92a96c42723130fec1e99188aa57085481451d38806474aa94c493023e5272a93c6a52975549610b932ea69f129c099934eaa471ff40fc474d8e9a16caa90c383008640f2a8dc11d281109fe10d827eaa2b237c0dc88eaaa0700ec69654eb8ffe07e25edc1f71f852f5e5ed8bd705853ec601f8fb0a9872d845af82c2a8430f7c273500f807a1c0c3c8808b07220e3c08d900ea8273f441935025a04a49da9b8c1231cd94cb63589370a62f1994334861b0c4a530a96ece2b023a3862900c1231cc547ee10b8204996332c4091811d197546ae9048116a29f10cc212482f828220bc996513f87220e3c807c523084e50827d7d13f229e48048d591fb007a3ebc04687050f260e4429187010f3207dc305902b07b215fc2a284d91cae086ca8a4faf841a07dc3058faf1cc638b40919293201e1c0438385230f321f5c2e483d90d3a15fc41885451cca136498b4faf807a3ebc29193f89f5f08340fb860b007a172420883d90f6616143c8867907223ebc0de81b7153d480689f914f0c1647ec8528daf2402083481552019b5e369c6d881232526504c80751fba9f6453a8d5d0a5227f46ac65291fb235600f489f808d0e0a1bf43808f7d229e028404494af256a2f24a86816b016648028fdcdaf235740ac89fd2dd229e53ec8fd8ca51cc60124106860b235600f408d81211c365004943813f226a44fc05151fb8c1647ec65392cd041a00f41bd80830e061e44045927f07220e3c08d84b71936148c3ba8587250e172aa72c391036e4ad296ecc831b5e453ca7d8db1041a182c01e92ed0f661c0c3c8808b24fe0e4408d8da50a464a1c89a514fa5ba540c376803d1c66399ca728e6f08221ecc8a7820d0dda00f43d987b10e063df4045811b023a3884253904329d64d3e17b934eaa0742943768cab2a36540c96e551f87de4cbaa81c6ed1c66540c733551baa364b743768e6702d61bb4655803d011a2f545ec9308aa37546c96e551d9efa4b42a8dc6ed1cce1bb48fd8caaa5bb1bb46da5071894e04e417b92dd022e1ac435b802b018a41c41045519824220caa8bc5d71f1a12443b85515a3ce0f3c2898ab6aa27182c9205201843600f482687050dfa1c047be860b2401543616a80491eea028c0e6950c907f0f3441f5511843617329fbc1f70c1608949fb483f8a1e20faa87c3f509ad428629190a0a4374714998921aaa1b03247c3c3411f0d542e0d4820aa483148c89a514ba482452aa84c1412659541e1e883aeaa0b08fc98951aba01e06dc8d55503807a5372a09c5230e0e1c0c2e487d70f661a74a095501a48212bc80351fb807a104c9a587b3036e47ea142c36d050953fe7be94e8a9fb1ae41ff85cea4034ad49008f74a9f7182ca7cc59b283532c66588ccaa9ef182c88754f58456077413e54f38932052c94854f18d725082a77c14923e5518e2a29462a1370da484d54ed8cd219942c154eb827e53a611580a6a9cf1824120827ea9cb105c812d02525254dce0999372a9c73274a70c123194d107e20f86a8a69b0bdc997820307ea4d328cfc0cb233d522e147948aa27f44fc38750578482415aa6fc3cd138d44fe3c8913ea9bb104ca6dc7b30f621ed43818f7d0dfa419c7fe816d22f153662a290daa9af535c7a183bb19f9535e1dc83bf19e5535614882930415534e34e8326a99b30e41dd8b4aa42f2ebc4079216a28b16248a254cb82b242aa909d2130b710cae1958faf0649525e35285b4a8775334a6586ed292e53347d4943aa9a3090410b827ca99f085c84654cd8dda0efc1dc9497042a00f4852808d0e121c1440287931f5233cc29791f50b72109c34e86a5291a33b2a65d0a51949512ea258708a92f525c8528ca529930854a63c03d298b4a2c04654c38a861602a4bc215007a023437683bf0e1220142979496a983009c0108078a97f01641d951618a9e4582a5ec69d291952ee2c485b0a973199c2fd54b7891a) (ReplayFast.packedGroup 6 0xd4a6d523da47a0e3aa01c4530fca42ac0ae9402a54302147be87710146122c9505151807a45448c2530380720eec026927726061ecc3d887b50f221e6437e838f250201a421480cb05aa51d2878c02121e1500e8b294b4a55303b4a4150d782824c02822c14923d1206e06c84868ddf1de4af543759efa1bf4a86904486db090483f41f38d261b420f6c11b22d5074e0e9824883470a2c14686ee82cb142c25084530fca42ac985805b02c9056e07990d703e607b40d1815d02b6500ca36881a8347435c07980b128f6068c1ba836d00f24aa440d56139fae0d5c0b081672106034c08b41c98b36081a0e1c03700c9001e0e480070385584630e86270a85583e068960d89e6058ab05c2b7055207eab04c14b245d105eaca8416ac0f020c8495605a3e6580e9129276a3d7110c09191eaa5eb047497a5601807a546a97ac8330e024bd2278c77909e1532e28784ad299557feaf6906eabfb0114afdd5c307fa102c8fb54eba9d61052afcc04d260541b68369580abef14bcaac55f5887646d2af9c3e723ed57c610595ef80560462844c0ef211219e4955407f80fe01ec02b80eea3ef0e0c8fb90eaab870fa4ae155ed896212bc854530faafe048498755eb867a3f12af4c2fd2101579e02c83cb008643f403d84610abe52faaf2c411244a4612af1c045044245ac7d681370171578697f91849f2b00dc0f28f94abbf010c1e5805900f921061228840a803087ca0042018052080293ac50d24e92e660558b98a12b04d484a44f1867e13c28a7c4af229d51fe205947ea7e316849f84c038c5a300a865c40b2195476e1fa91daa4a31a4c1fb51ffa90e1c3a8f5d1eb23fe1c049284f9181623e42aeed2ff1069576e2338508a4eb128493a55d98282575e024922725d9575629181dd22d9574e1159038aba302147be877100224612ae7c37d254d42de0908141216e1c0491b8001000a466286ed0b326760f8c86e55958f6656543d855cd876e435aae5c415277e1ecaae4c03703ca01a2aaec5352ab9571e022928cab8b1ce40a852b783ca4adaae1c59f21d5539601c86fd0f265392ae0c78d003a4a32981c3bd260547e62c491f903f1408e0fc9023106956fe2fc8ff721054ef61dd93bcab7b046c26155bb886a0e5a9f8c21727e156e61c689c8ab6f0c0c10455b59d023bf40a58dd4ab6717bc1aa86d2ab63007c012807aa5b70d4c96d5119a2324dd2ad7c48d010a480aad6c2151ca156ae1a6820886570aa41b5834d065556a66b680531a2d569e72882111ab94da69b480a4ab4b01a4a86917881e303c409191cf0fb200043859236ab47087428355a1891a567e25e87b78fae1edc20a5147884e451aaced37f09c5566ea1184d4a35f128421c91aeab33147488453d1895a0e149e8559784524b92acac72d1efa20baac9c0590762157c03d5591807a0dec04184930ee21c04abf5351876e4d42ac7d319003a470aac6c21326fa1c2438388050fae437c1ef949eab1704848335589828247ca860c08f0e121c1c40287d7218216daac3c0ab1f6d4c3606493392619561614d81250e661da2a2bc6610a2a515aac1c5970a410ba61749186a52b11cc94a50e79efa439aac0c38307f24952278c68905dd13ae27884eb07ed55fe090808aaae30ef491d556f8432495aaafc62d1855493692693e4aa732f5ca9ac2152a4300ec81454ff877e40b497654dd879a15442c15491826a45a2a42c3bf082648948674fab83ca3eaa633c12d2abd3126624927918cd50f62ca83ff24a94a3e1659156a5134294316509585220a3c111928897330ff40949094852b0a4414a8b98a51b0fec29e83c907312f5e15982b1054e0ad482f8bd6a5130dcc192520d8456521261dc24929a92e66095811096bf14f4a9a462d987618b4149829116be08ac5cc8b530466413c5c54b99a5164dd43164b5f8c5a092c599820d16be2e645b1d2ff251620ea5afcc3b16c62d4cab78b5302822d7a825d04b22c548262fa8582a1c300e4a9c50d187f614f42e3505f843e417614982912519310e1dc943e987f08745994c3b843a18b41258b3297670efca1f4b3385660ac41498291040608242d08248902f0a4c148928e8c5b2edc5d9920d173218b440b8141023a2ccc1068293052200ec045870129fe080a5f3c03b22f92f0e3d992890f612cce3168817023a2cca40bc62d102e2f0c9458be697e70ee47d74bc3a412046c599d28b011d205e59980530c5a0a4c148820d042a2fcc904811b040600ec115881701152cde01a83bd29b92cce3168bc316662fcc59b8c25842a2fb6945904c96672f0c31692092516046c8338b32978718b45e1870117ce482408d803b01152f9e9298bf297872f9c5e18bed17620a4414a949097db0ac415a91e702cd2f9e7be8291052a2fb40519185027e30945f34bed9efa18b45f68c2585620a4c15a8291052a2ec48f3816702320fd410b820897db00045f68be382465022316c62d0c4255c45ac92cf20be02b402090e117c6011c0299521207a310c2a1943d18492f8e02090e11efa0a4414a80a3230a04fc5f18be797ce417461f4be39efa028c09f8c3b17e643443d98791279e46fc5f14c3b85220a5408c83e723792fb661d805317da47ca82fd2cf2afe417c0248b32a0bf3df41498291052a028c052813f0456417c08c557faae22d649678f7d0526)) (q (ReplayFast.packedGroup 6 0x275638489b7100a109ca3585b88b3f13ec1ab80d50daa18a422d44218f1a00741e490ed07d2167c1cb8399084242a24e7c3bf007206dc9a549cb868203247ea49c9877e4c124e2c4f5210526fe1f485a521d526e69ea8672936f00f480b839293670e1c1c183e509aa11024d7c69b20c526b640f872690470d1c13283768fb70d1c13383768e4f0b5c339466f86760bba16ecedd2ab635f2037c06f05ba3f4230fc8351c6917a64da8d2c88d31c9c0ec8d3285cf1a547ce406f9ef601ba0ebcd6b0d4a359a07cce29023e385a04bcd930a5e35c2037c313062201bc16e809701f201c44d988231a6611a416e809700de03e4189831100e246ac0eb8823062a0b9c4fb8d2c85cf1a9469d41d99a52047c693409780de0c4c18a819913ea0dcc03788231366187c188831305fe025c1738a811ac5025e0c0806f104611a44d9831106260bfc04b81d91ae20e6c1ca801f07ce27144d689b9022e03fc6a241d9938e56e44e740979f6e025a0ebc06f104626cc30f81d70332076204bc097013a007c1f38117157d0766188831305fe0c540ec82e7812e316c04e41d993ea364a0ebc06f1046187c188831305ba03e469b80718082025a037c1d905ba065407c806f00e2208c30f8d3706220c4c04f83e907ca0bfc1038209053a00ac30d81d683b30b7456582dd032a03e403091ab05ce11a44d9861f06220c4c18a85810b0a076413c85e90cde26bc4db8b1b154e18cc3ed8ad8936f2c4c5918aab15ba18dc3ed49af8b5e06dc55447db839a09347f5466f86220c4c17f8315149a3f9452289af159218d43ed866f0ce60b5c55486db153917a613c81951fca01c4525860d069217a405b902b07ce027a3edc8210fb618d44db8ac315622b1436d93a8936f18d44db8abb071a39324dbc8210fb6207c3bc89b70db61a7c1bb8ab506920bc453f49b7a75249b433e8ab4935f2b3c5608ab3159a2a6c568863d09721a0c16b86db2725208e2348a0510460654173858504f226ba4dace4d024638a24d7c089016d208e16e89fb033203e418a83130622208c4df89fb033211a430f835901b24cec01d89af0246085471949af936e26d44d7808b0b5e1c1c83b8ed4937f27544d684b91391208e16e831505fe0c442348a0513f6208c10a8b96904706644e989c7139e27544e48635071a208c36d89d713a2119c7f289cb04ea10644df842d05ae3fcc9b749fb86222734189831513ea11a44d9861f06220bfc4fd82151e620e6c1ca8c5b80424d624fdc46913f52e5e4d9861f1cdd2b2e326829c957f271c4e789c5135a27244dc838d01fe3a4a502c64d0a070b7414e446988d20f641b9936488d30b74b0e846908f226cc189831513ea2814b0b961b03020dac28189f918b6522a502c2dd056e2afc1bb482393aa274c502863b106e208c3374abf85ba0c4c188861f13660edc23c8469157e0c544fa82b703022b2c54089cc95973edc04e829d07c60f9c30e85010daa27e4b118f2e957f2afc18a89b306260b74565806101f12b2e23c83d919b602e44fa4abf88f226cc1898315032a27d471f4a4d949a2b2c25c8abe9503083c1088d92940b27544e289d30c664ea24fbc9f7140a0e344f84a7f95021b6c53f49b3862226cc0cc847908f60bfc18a831308e2543c5cb90372796160281bc2dd03ee40da0ebc34703ad4f2e0ec8206a06f40dc1bb520180824b9281bc347040d2e5e4d9819926c929562c285810a9a18324d9c313062a3dec269461f86220c4c18a940b0c3e53c41ff847109a9187e1898311279626ec30f89b29377010481b461f85ba0c5417f83130622187ca0581150692522c30d829c936748041898a5513660c54188861f2c2e0a3c17f8313279626ec18a83110b9209e416e8b9694ab0a3c18a83110c3e585c17f8313279626ec90085c905ba182c88d83770692295405b87271ef627d4b105201862a0c4414782ff0626187cb0b93cb1376502ca039201069240aa4ddd40b033206540c0836b01d6045452a89baa797187cb0b83150622502c18982ff26ca06640ca818106d6045452a948b137719ac4fc89bb17e14d9616e80f8a4030b7418a83110b92182c5254b97972e0dda815d5db0a252e5e1a393128c3f0c54188861f0b920bfc13381c88c3f0adc16e861f032a0dda529d2011c59279673981211a7526ee4dd89e501fe26ca412c3e507e6173a30fc2dd056e0ddc0798311062a501c30f805d0aaa20921cec3fb0739187e18a83110b920adc302831322d20c447bd94f105ba0ddc0c083151496036414e861f0c3a19343698a5508b6294a52ad4072c3e2e5c2824a5388fe140c4fc83b713ea33fc78993cb1b2127d64fa89b294a30efc8154a4b83320dda178c33d05e100c6451803094930fac9b24a4594a6292c52a8a4914a2291431e86db09e2207c33856278056082ab12c0730b01588e7ab943f1ec958866c88d7113f211a44fd49f593ea27fab0fc3e307ce1412268c3e507e21342b0ec19500ea03e2b0dc2dd07b203e2a87c3e92a1d280627080e893f328044fc84e1137558661a49614ac2f199c1a5948a83b30d1c33481d929155856088815ea35740cc07c4111a3560442aabc3f3005e082aa9fc4b912c152be01a94ae93eb12e44fa47558ef61d52a91c3b72a7d42d607990b4a9b7513ca91529b81e601641e7929aa96b05044199556a8eb) (q (ReplayFast.packedGroup 6 0x22c45774a1585962a84458cfe10c85039e165806301ce1c840dc8fd927322be22f2c30104f20d2c52c84eb14560b947f2819b144d13ae13c834b14b20c0418884eb02d6066c51382d90bca032452345e585b251ac57044eb869609e452c8a230da6179c36a8319062e0c041888377058a0b842f28a63142a13ac51f88b094c75104570487b83a2272a2f2c87b144e13ae2f284eb14bb025405b4a59832a3e3a511c3010622296416682d91445296634986950c4e0c6418b830104f20d2c1888a6303360ddc15582e12916285452c94411445296651f8a47a8822a1a51fc16d019251ac5724a1594ba28545338a3f148e073c31c82870cba19cc40f81b91396299452c85bf26c5298e180831714c62a2c513816d06020c44570946d144d2b9657286331fda19caa5ec0c92055522e2f392650ab20e14203947987ee170c306546d819251ae9388fed9fda038aa2ec03f281d4e869d08762a88318e47f49270a81718fcac25075a39641d2a03d5950829465e19a81cd059e465aa01c5950c0a17e29f4c489090219dca2e51c9a19e08cc8e4484190824f6a9eac45501ed4f36335946ca7971ffc87a538fa71e10529dec03d26352c7e58e8b1f0dc22c029d4c43929194e4e29791f50b72109ca5e5387a5164dd29b2d28b2635496e302925aa6bb087c9d953599efa16243b880111f354b0635c8fd309aa0e241f691aa9fa73f4c960843326594b862cd92df843e4e12944c66b0cd20eb229cc539281546ae10f859b1f4246aca7e526da1524c92290c3f9094612948548395087e1482925c5110942500a290c3ed07ea41a42a7924b0a4149861ff86b922523f4c26a854f07da560c925c027076148b63d9820d201d489e303925aa3a30ab41548166a357128c1f6955ca2d356dc04f5153868e082a892c3f307ca08a488cd0a30b9942c6851822910490c1e1838208a1471abc35a9062a13b123435284baa12b079401b870ca10f04eca785077825e088c2835037807a1ae49c285c7041a454a815c33d203a054439d8780a02f0d240b3500d825650022f1c6c1214e178c1ef854509c6110ca5f4fdd8c7619fc28b86189fb754740514f7b82ca475c20382009ef341643ba924b097d3cc6000922682b70f54287815a9e5f07dc6b5c21929cd015630481f70162428c02a4c5b842607e43fe88071efa1c2c7cd80012635315e02c83d100f930fe1088c3983ca4db2615c3bd2249306e2cd840307ed2eb634182f0821b052c975849902192e5e102820703560be48844b73877e0124a72871101492d8e11986c10bc52d6601c90b12569155e02e855707612cf61158b2384424eca58dd3bd25692c4e1c885230442442a386c049256a1c347cd4803891a43d4352922d10051d5e9a5925d08264c140f081e70f623df4051834101921d5a56ec5950c0e506a56cc21520992b469e6934c959f02143b84acd85a618dc0b78fdb24c12b2e1a59082959318dc20c87e0958b0d4ca204ac3895613fa560c0cb01cd2afe3268abb85be0a7255ac0cb0832112c7ee80e4956707cc7fa85cc956307dc9ae40798d72566a02bc13b22d1015603c805700aa51e203cc07900f607c40754a7f87763eba3d7c5890f5d29362139032852b429414a4621852a2edc1b98bd70b4e293214ac62d178d0a4e5e3862d21a60a4c5b99563164e4e445a9829500920a4c5b9862116fa4bfcac792e093af470c00e91d88c430a9c15882b505662d4c14a94c3092655cc96f808505262dcc5eb862d0406143c9e38b8b0b1226043ba429580920a542d9c13f26010a5614a862c85270a4c0228b5885270e7c15982b505264a2402f4293870640f2101c2030b6608345994203aada55ec2d9820d0406275c316821516f1080e2d9820d0c5618841498291051e080c1338269064e427435d49d786e6275a526c21713af18ac3108291051e0c9c19281390d7516ce5588a7f13ae2de410c8a7f0b662ac44eb8b79015a0104149829126b2026a4ebc9d714fe55b4abd858905260a44147803b042e080c1338a4c8b672ac453f85b3175a2d2c5bc821705260a44101822b1033206482645b38b6629fc10c8a7f05260a447d68269040516ce55889d714fe0a4c148860b175a2d2c615957b0092162429785b30ffa3df4abe4ab193ae29fc9c88bd70c5a0a4414790210b6a1a741b98217064d275e53f89d715662d440fb8ab09567275c62b8ab317da2e2a559c9d714fe315c84a862c9563275c62b862d14fe2ac484a8b8a956318b4ae6953895571b6c4a54aa7806a2a9c0464aa99ef24132553d08721151eae2e086db12911d861df934a8d9716243fe87ab2936201c3b08f7d046620b47cd80a704ae4dec19c800b09be4e1c34386ca953b1624a4d8f7d046620b47cd80a704ae4dec33e83390016137c9c386ca95374fa4387852323a129fe4eb8bd70b4e1832526d4d32075292e1199368948b21bc502c6df10d527de09a8fb693af18244eb8c3f13ed27ee20a900d09c927de4fb8b7916962eb482680490e023df44fd49f793ee2d4c593804925fe27ee149829113f527de4fb8bed167927eeab580a493ef0a4c148904f045627dc5b18b2c93ef4134384875f03ca09524ebc609187e275a3ffc7ff0829275e304860524f255ec1498291209e08ac4eb89f516e62d4c97f8f8293eb4a2c92949d798362de461c91191759) (ReplayFast.packedGroup 6 0xee46fc9367027604bc7a594071d4d19c60d18383070a3b8c1dc8ed88347068c52e8385147e27943c786711bf2295c7238dff01563264531c039278129761c281a3147e27943c786711a491e3ea6b80ab1b1e0ee46c2467193ca28fc1f983eb070a297453186711b0a368ca1f8da10c0a45243d892768ce319c452b8e470346298c51f943f007e02ac3c793af1a151e3e3c78a3f007e068c0558a6314ba295c7238d0d03ca1d823c7ca3f007e0fcc1f283eb0c0a45243c78b1294c7297452b8e4713ca28fc0d183f307d60e147a18d8f1ec602ac67e803923fa07947b086051635297652b8e47212a295c72389e5147e068c33888351efa1ec493b8cfd0156363a52bc9e5147e068c1f28385015e02c46c794d71902297401c83910a463e948c18da093cb39ac51f8db90ce2581c08d808917be2f841f2838914ae38944f28a5b8a223f4a52bca3f07e200b4089813f2c09291e99684d683470e0c52d8c37034618847238a471e72182c5304a478706296c7968a4714c633a452b8d7914cb00d4a954a63834642947234a6187e60f94112911894b7296c0d18e47148e3ebc0118a6123a634ea530c1a31c8e0f9401191bb0346391c52d8a471f5e36841c28e471f5e36149e78a5d870a517c6c24a5b8346391c1c28a571b1e3ebc85294d694af068c421ce4707ca008c8dd41a39cd6291c0d18a57195d19c61c28e6083470e147308a3f0072291c42c884306f2013443493f921221bfc926940f0ae61ec43da87bb03d2198428a864110d61e6437e81a30ce24a0496b881f1042032c3f78ac91fde524c3f54a4787060e1452394d71e4e0ef46744a5787b22162523c02300523ffa521cf7f2099290601c8cae947f0e0c72a42ad855a406221fc3f908724bba21bc4a1070610fc21b9074947b04fc8064a378b360bdc10f95ef041128ce0178208946300b4089830b023128ae17b821f250905660ac906a944f00e4a7f4a1f9ef21eca50ed0091c99109600e801f08a210941f683ae88ff199423f4a19ac4e045a3aec213149608cc000875c942f091c2d082f30415284e02183d500fd28461e490ec9217408482c86a52966437a39ac2e104ea3f92365c6cb0b691bce48586e112111a5616c8ff10d290a8e14d87691fb21bcc3c482a301c51a5631b86728c87032419b8fd484bb0b945088a130c862b5c1a3825d06ed190e5098a110e6a28c41728695154a0b5458785690ac209bc5848b0b06ee0c04188834915e62ba454882890c8621ec3b14a138d2a284a130c34704c20dda509cabd154a2c3c2b481b7161128464f9819b160d283e165863f20011cd623d8b068d2b15d4587469386663f1227dcfd926dd13ae25084d481cf409c04740df869613dc04a8acb09ea1a5427595b309b60c640cd816b01ce09e452c83111456018427d80df143e28cc06785ed0d0628da06fc0df15122bb407f80c90d25037e06f87350676184c5498a0da742045239ac6131505037e165833d01fe03240a8873501bd13ee1a580950d2a56cc56584db09ea13dc0b5827914b20c5c1888a0d14ae13ec5084a0d8696025434a86d30bce13dc0cd831714e2039c19d8317012a2b2c27a834b0d2a1b4c2f38a2709ee066c0b584eb051209e452c8319062207445068a3d143a285c0678a1904f20d2c52c83170622284c04a8acb09ea13dc0cd82c9147e283a51eca3d14c128fe2bb901e947b0324165887b22a928365208a0d147a032c9474a2b84f2087405a4a278cc2198c5374a198e321decaf5490f8cc60a943e6844c8ddf0b34a2046938d0640aa2f6c0ff2055170e07b83d9255513ee3098a5a812b09e41a58311062e0c6407384eb09ee066c52c80951432290c5398a61022a1bbc3b1411585964e6204ac095022913e69cf829a822b039c48780ff04f20d2c1808317063213ac27b84fb022a066c0b58a59146e1a0c5d687810e6613e42e18e25024a1a9471044f9869617b493194650d26136c1fb902b09f2033c519409581ce243c07f827906960c0418b831909d613dc27d811502d6032404a85ed28ca1b4c26d867b2055025670a80950b86386c6938e21142b00ec9b2490f84f20d2c188831901ce13ac27b819b14b2287c5448a9705964e643b187791f8e285454245e58972387227dc11503360d2c1f284d509f61b4c30e89b3116e22844c380ff2a7e387227ec0ff297913ee1f283eb20a913de10e8279016d13ae18b8301069609e40c28377055a13acb0a9017005a13dc52e85ec89d706141a5827906ee0b9452c8319062e519436992e909d613dc27d861d1366120a073c34b04f2039c0c28377055613f42f7824889fb13f40738185069609e41bb82c5055a0c5c18083110bca1a54487946502c6045c511c02b209d243e13c834b01ce06141bb84fd058a0c0418886cd09d6510448745e58daa13cc53144fd869609e4073818506ee0b9418084fd0daa13cc57b44fd869609e4073818506ee0b941808933055a13ac366816689d71a4c34a827928ca13f4a3c40e786320c5c1808279062213ac2f280e715c62a3c5348afd050e0b2c0b680c927321d8c3b486f301be018450a8ad510f62bec2f3860d045202d250ac2790bde22c610f860c90f7198443d40e78bca0c6418083110ad215d407380c9150e29d40dc8a8c81cf0b942b985750ad209e47f2819b02d62b8450a80e70596))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc3b58a3f0fd22bb42b985610ad214cc38cc9870dba2622299c719030e14ca38cc86d0dba21ba299c35d06c60b3c0ee8383004600a4299886d134e256c4cc88bf032e197c0e7888b00fa018c0648b4122ad14ce1ae82cf03ba0e0c01180290dba21bc4ae899b132623040cb8661039e18ec28a888d00fa14cc03180c90fa22d0438c476b853e1eac1ac81dd00e60fcc1f883e507120e0c0118387005200b43b585c714ce21a429d856f1f96255c4c189310322061c0cb88a5022622ec443807d01fe018c65a476b8f560a7c302876b0ad2087c412476b80e60d8c128835907120e1437985f52b664e5c543867b0d2e136c0e7876b15aa1b8457284ed10d624cc45e89750322033c2f688a68ed7268c4368935130e06440c38197115222fc3b5888a915b2b544c347e98dbe2ba447b47ab853e290403983830f561fa444890a318220d8c5fe4891982a0d8c60047e983ba1fa23d5c3830f56428c60a81e516891fa601180291f9d1eae60881e516851b4e33286ab8b4e2f5c851429f8f560a7c3328383177a428a14fc29f0f562af41c483850d561b4c7df85f506aa15ec92c84db133a0b4c4c18f8109da22ec4b980cf1fde11b44b346d38d560a7c3d58abd0b4e01cc1c483850da6080c3028f6f0fd223644cb857712b2428c1c183850cd630a41d089748fd30b4c36f8993133618d428a92f08da70fcc1f285cb15d22672355c29f0f5601cc2de8a470f56171429d83f3071200bc1c38fcb04110a7e3d586ab1192224436989470b4e25142de85770aca24fc4a08939128618d428a85330fd21f443f788210c6a19cc14f82d9266a21f41d084671279224635587ab0b8225123d5cabd0d56169c03988ad1122231c53386050ada15dc2b28a85150e2a843d5894112922b8c9cb863b0a2a22cc26d8533127e1fa42768fc1127a0e84067844c954301cc45688c711222a845748aed934a1b744d14aa1915a01cc35588c714ce15b41018667152122b655e86ab0b4e01cc1c483851192236c5458aa10bea235c46888d50c0a15cc2b492e9272e232c46988ad09b613b431d8515119e14cc1d080cf0fd23f0422647ab928e252c3d5894495d31b8436f89a70b822682572c07315aa1b8436e92e913492b8e0398949128e1b6c4a592e9127d231e1f983e50aea15c42e346ab8d5620e410f889187e60f942e6856d104920e61f9802f0fcf0c1418c82088da70fcc1f285750ae2172a355c6ab11ae17042de88c311a60c540de88c48d57290403988db11ae181435588d90db62374468834b0da61b5c974867b0d2e136c27688ad118e233c06787e705b6231496592708fcf3f940b581930bda2242355c8d711b6169c1f983e50ac215a446a85cf11a6145431d85330fce20e418b83011122231c34186ab0972234423788cc95c3235c170894495af06444354ad58dc22612565c8890dc221f255ec3f3005e087c1024aa5868a082a550c8db0dba237254bc19b10d12a4e333868b20c52a461f983e52146087c2e74a8f87e60fac39a82e10fb6180a546c735031e0cb247dc95912b61b6c4ae46f38de623ea545ca8911b52a1e54389989513232437088d8950f265c3708942950b24e44ac86e112b52906039860b1482417c5304a4187e60f9411285cd0cca199c5208a839342267436f894494830c145204a7584da21a2539c8d714d306e448f4a67933e2674370894494bb21b40c88986948f268436f899c94830fcc017821b041128fe4d086dd133d28ce0318886834705248bd4073870a39840d18e3700e634ec1c18e551cd640941dc803d0106068c31683f107ca0e241c3940f2126109c08d8e7317c2291a518c2e104c120de0178023005200b49c14767858e558441b876705351e4e1f88a308f1f014c8a841d583aa1562039c0731cd519c61878208838f46c449d4073870639540398e470ce247541c2878f19e600e40e387930f6a4bb23c7c0731c8e19c48ea945f1482071e0398e470ce24754113838529ae0fcc1f281c7072119c60398e470ce20f941c18023070a1e3c0568223013e04bc51994d7287e39f2519cce91bde55d474d484387e628ca3c7c073108519c60d18dd303460e1477180530ce201cc72383f3005e0864102822b24b901ce0d1838300e63b643388a6703460e0c0398ed9070a3b8c01792770f623df46e98053167a0292039c3831caa0e1452e80731eaa1e3ca1f407380464de451f8a5d049618342e983b924ee1ec43cc87b90ebe0fcc1f2802f004601cc534916914e20fc4016820d01260c0406f8257022e08ac52485450ac6136444d8e07023e370a538c3e50046026c18b809880e728fc1dc83e5004601cc04d809910b20c742b5857714df214c43081b9109901ce52e824b0772068c05c8a6f14e6232c039887f02de58145384a73a4ee1ec47be83b904a23e0c538d43f1c1d29be12581a307b202e2534c9390ad615dc2b18573128223244a18947274e1faa52ec023070a565c8b5812f1cc249dc7398e252b2a36e251fc1a30c5a28fc5f09124947f068c1c18a3f14ba3b64533d43f1de9297651f89570496068c1f9802f10d202e403b807511ae221c52b809311e2094cadb894494af0f94011802d013e22940b681711176251418082ad2c3128fe1c186710f1e37bc4f2813b025e3cd4a038e9a93cb0f9401193668f1f19c41f28023070a) (ReplayFast.packedGroup 6 0xde41c2894714ce1b6c728894b0d4a2b5c2b285770ada250c49c894107420e8c2d785a9127a23842cf831d06161e4c4598911124e3a4c0df81b30202041486c4ad780f601cc4a3893f0db6252c14f83830d3a299c7288a8915aa2504299855b11aa250a56ac5af03722476470831d122123561db807b053e0e0c1c383850a8a0e842c0893d2c22400a44bc07b12890c1e18e8306912713c444b8893063a2354449838300e60a7c370869d00f6299c48e8fc904e221aa48ec073053e0e0c3708ad506c62b5c93448d580e60a7c48b8aab11aa260c4c6891f08ca25cc0dc88d708ee159c4ab83a11329245e1c183851e461a9478f48d5853e2aac0398383070a39443528f1f0aea2c6c2b08573122e06e446888d511960e8423288ce922f246448e89130742119448b4b1b870a0e0c78f897b0ac215cc4c58953152f0e84232897091270a7c58d8a970aea2aac478898d0b5e224a54bc29f15560e0c7288b43152e16bc5dec7d111a52d0e14f8aab11862afc3e84b1b80e61b8434e807b07e600bc5338b1b15d9225e1f9889709e22d061918671805e19c244bc89709e201cc4d186df134e01ec53383f3005e297458dcb1b04092cf61c48383036a06dc49189910cae150a58dc3f3005e56cc34b820894bb01cc03d8a6714ba21b4584c09304e202da53ac27110d9225e278889714ea0c7457b8b0896170e847244b0992460a7c5558afd93222bee0dc88da95570e241c18aaa95ef15d44cf4aef8ad2267a53ac4f1053e0e241c18a9714ea2aae3248542952f0fcc017830694eb225c4c888f5136706f4491489789e20a7c1f9802f0c8e1aec34883230411224e1c18e5089e313c444a8a75157e229a278ca75114e26cc03d8899053e0e0c1c382c7112622a432384410d7649cc44e86911156191414d889709e21d8a449c9b3053e01cc1c1889294eb26cc03d8899053e01cc16986e10dbe22a445088ab24e63e043288653111e227444a8acd10e229d428984db09da414444f4a759142065c42449b380f622640398389070e26cc53a88a70dbe22ac452866714ad29d603d889913660e241c38665114a295e101932c9467557c99649b380e60fc41f284d51152135c370846f114d23a64ce89a10db6267a3b2c3f10c9626ca281cbbd265901ee3b2807b14ae140c0c788688a070fcc017850314660fc401688e9022606144344a578eca01ec1f8802d062e0c0418c811711d229c4523c19b130523a645283f107ca0e0c4128a9709a91d961f9802f11d2081403d876504ca21a2474c76500f629d2463c26d1045224e72686a51ca102661f28023013209b404f476580f60fc41c1802d11260c5c1808117118e0ddc17188a50eca0e0c4438a571c51231e1f9802f22a5224e011802f00f60fcc1f2916907e60e0c017820906060bdc463407b87e60f94017802300f645a410e807b91d201ec1c1807307e200b4449831706020c6408b87651152229c36d88ab01be2bba449c07b148e1f6c157829f11d229041018073155623cc44988f50db64d8c47b489387120e0c1c3831b265a17a44494aa58602082a523c07b14820fc40168af9062e0c0408b80b715dd23a603d83f3005e0b943ed88e904de0812474c07b05ca1f6c1f9802f154a0dda03dc8e90ae615d403d8a47043a2bda03dc023005201ec0ca807c948f2bdc474826f0ad215d41888a47016a2132523c0b5148e218257bc29f11d219942b985751466080c1f883e507120e0c0118029005a0dcc55588c311c6213c0c78185032a066c449811310ea01f40318c73193604847e98ce291d30a7c57b8a3306e62aac474819b109d2aae1c18aaa95f30fcc9e94a3387ca008c5194af784de05ac14f83831ca201cc188831706020c643068af703360624435884910da2154429884b0d4a0b3407f940a95ef0c0418c83f3005e2a84579c5ef04152bbe1c1876510912ba62798fd6957b0e0c41285110ec92aaead695a6948309bc1f9802f04ce0812411c8230409224603983f3005e081410488230bde0c141728aa0904b28746964503860a082214fc50314820e1c44882030c0a0a7c55e83470492087c55582bf104a0be48034aab87e600bc10f8208954326144c486db130d2a4617f820889fb22dc450892d09fa220a14fc8910a060a7c2e085bd062a1f42523c1b910a522461f983e51122087c2e648c78eca2292448c891118d28ce04f818f0135231e2818315053e23c40da891e91230c6428147e98ca21102281c21f0a06238414f894500e60fcc01782090fd206dc4a047e987120e1c2b485bd0a76251c4a48fcb155517ae1c483850bd63dba3e8d515036a06dc48d4533927214cc2b78a668f5714cc533856f12ad14ce2b585691509140e1c18a410a66305460887ab0a062094858820d1aba3be43b5c03b2989140e0398383148214cc60a83851dee30443d5829f06b207741c390070ed615ac2b48ef9150a0ef466a82f90a051dae52083830a661eac1ac829f03ba01cc011802914ce15bc3b5807d19aa28cc4ab476b80e61eac1ac87e914cd14ce3d58359053e0774520807307120e0c011838700520d8c129853311221dac3e8853b1f960794662850314ce15bc03e87e988f6260a281c53b004600a42b585bf00fa140c19347d187062ff4548476b86c60e0c5fe8a3f0fd22bb42b48a908a670a7c12987ab0b4e)) (q (ReplayFast.packedGroup 6 0x9ac42d838d0ad22182135c47700f609ac138829f8ad211bc475838d11c909ae0118029146602e212fc8b9071a22d20c6c19110a20644425810502fa11dc0c6819102d6216442380c90aea213403181cd04a21c9211cc9550aca232a0bec0730dc20d644538a67115a140c0be89330d2e56cc1e083f3005e4eb20bec17d00e60d6437083f3005e0bac341826b159608e4163892104770c74104423980e608ec45682eb06b2140c14f8a6704720cbc479825f11610cbe1f9802f041a082211cc23b115a063414488bd066e0d645338389070a1bcc4358b0911e6093c337877d0efe1dec3ac878906ca08e40e581d10ab22a1a11cc71d028a08e211dc8ad031a22f419b850306b2299c2e985e70bde2a1c37981d110d62c24479824f0cde1d5411d426b85120d6403986e1115a140c14f817d117a0cdc53382d1019209ac38e826384c6179c2f78a8703a21bca131c1cb00e6299c1c483850ab22a1c0e881cf0de62a2c1aa826304910a7e0398a6707120e143308663150e25d42f3855909da0adc36b426b80e61b840be88bd066e1df47e2417d80e6140c456835914ce1b841c2835702fa2b9457484f30b3e49942f7893312ea2a1c58b86f31eda0a240e8826b00e622b428184f306ae03440b3426b91120b44065871d0efa3f1a0c1c3570306583a093c3571ee50416082832f00e622b43708579024e0a7c490412780e622b41ac826b058e4e643b4873300e61b8445685790966046c28185af02e2049c1c285110a16117450792dd1c62111c4ba45798d3e1174490847112ea22240b880cb141d0cbe08d8073115a140c2d786e107e20f9426b8969097227942348d33070a3964039835914ce1b8403d832f1cde182c71f8e630adf083ca9b432f80e6140c1ac8a6700f60e0c2d3943b0a5e38fc4c7882704a25844ad986f2820b2afc19781050ade15cc2bc87bd94e62632082cabf02361ef4082835900f6247444b85750ad2295c25c8915119a06e44b14a57a5b234ca44bc38512ce255c25c88971cb1247608d8105004600a448e895712a215d4519c47b00f92476011802911aa01f423d891780f623864c189610ad2237e1c6897a91ab01ec2b88575119f26341c68966865f2afc08d8105070a0cbca9f84b90242259c4b685610ae616bc2328965129a38641d0895e865f046c3de835900f60e1472c832f041a54dc73148978776329a34fc383070e0e8e32c8440853f046c03988ad0a0616bc1f883e507120e1c26b86591f9624cc288850b08e222240b88e1301fe058445e426b88e22b2a082c46f0ec901ee14f826b020a046c3de869f00f60ca417b83a291271c6449f47bd87e20f9426a846f09ad1a7e55f829e885b10b449f429f820a046c03d807307e600bc1358a670f7a251c4a486db129624fc2d7829f0d2e56cc102821d15790a7e082811b00f61ef4039826b1292251c49f86db129616bc14f838314ce3944352869f07e600bc44988b315e62b8a449c92702360fc41f2838301fe0bc4749878109ae1ccc092816d108b11c443e47bd820a046c1f2802326ce041408d807304d622b428185af1579196e1f9802f15e516be1f8802d022e2ba4089450395da1b8436f89a689e3065c42b43798cce1a2c101906284d709ac082811b07ca0e0c0118379020a046c1f8802d24f50e8e1c1811b07ca008c1bcd36710490c1e45d80ff126109ae1c48383070e2efc28141bf87e600bc18f8208820b041427883f3005e0c1a0d9c269040904160d9810509e201ec14f807307120e0c1c381bf0a460e8c3de8a67115a3944264865b06f2268c4908aed0b5e3f2c479826b03722a22135c3f3005e09aa1bcc3a3037e148c3de84f1020a01cc0d988ad0992196c03d8389070e1b8436f89a71f962974193426b84d60de23dec10509e2132c4c1807303660e8c2788105099610b433387a187120e1c52b442d93121b7c4c243a38746199408284f107120e0c1c3813914650e8e0df83a312462bdc57d43a3837e10b453483a3037224621d1c29f070639440df85af09e206e446f83a310a510b60df863b0366041425984f10f42247c4c18465099225cc4b38419085a1f0c37a926b08f6221a3d0c1bf0c7601cc08284b309e20a7c1c18e510d3e15d446288d1050e132423288cd119e198c20c842d0f7a149c37b41bf83660414278807b053e01cc1c183850f4206fc4138aab11a626344bd856508ee11944c58953161625c2413ca67151615b44c886e1131d1e861c483830996523c4bd41bf89e206fc4c6897b10c20e8c3e841bf820a13c403d829f00e60fc41f283890706150c555865514ce133c0df8921036a0f06479886b0747064458441bf80e60a7c0d98aab09e21b844918a5d036a23d20d9c10500f60a7c03983f107ca0e241c181b30a46150c555864f0cae195429989471292299c48884cf0db639442b6855b24e2252c4648943103e209c0da81cf11aa1fbc3d0854b29d60f020d9c10509e201ec4a081b31292132c49f41b3853e0e0c44b8e5109e201ec03985af11c206fc4a386db12960e8c0d988c8874713c41f9802f04d60c2c1bcc20b06aa17bc0e941bf80f60a7c44b84f1036615d446441b387062b54728410589e2224c1f9807b020a2d044a44105853e01ec0828aab128206cc46481b9036e24720d9c575128904161c18073053e245c34e807b108a) (q (ReplayFast.packedGroup 6 0x7340b18377069222f4277c4f905e1058e14382a905c622249cc87631396058c7ea434785920a1c1a385eb0fb6265c17181cf11124e643b187791faa0bc40b1c0cb117a25d427781628c730b840da88d88a130cd4018807309fe1b6c4a386bd11d22a841f9802f05b614243ed82ff041516fe13c886a8a1301cc36d816b031206640c988bd1112229c064850905fe24ca284c67d05e203fc2f6878109c21ccc4ba8125097211744b444ff80e60cd435e8aa1006225244d184ff0c9211e444582d90a1205ac0c48193117e22a406480e305fe1c7c49a87790d120bc2284c031129213fc189863900e60cd435e8031129213fc55086490b7e0fc41f283eb005a135c28984630a120d2417f96148c7301cc19a86bd11d200c44a48639055919262df896b0062252427f8073066a1af403d88fb071a264416d8fd08b7f0cd4018894900e61af447485bf0c7309e443645bf8d7a01cc19a88e9040600c44a484ff0cb2184455082db0b7e0dda308c3f307e20aec1a289ae8b7f066c43644ff866a268c03986bd11d2248c166863909fe15b44c8854b9fd24d0a27fc8db12462bf427f896b066a268c4918639059a0a1c03986bd11d22a842ad856b133223ec0e7865f08e21174339888b12ee207c06583a10fde3f54361854a89ff248c2df84ff11b516fe03983350d7a23a403d856d0aee26441c688fa8af3066c1bb44ff866a268c31c872710423f64166829a866b1af419a84ff06ab0a3c1aa44ff89fe260c237896700f6247c232847708f625cc4ab8887119e0b2c2b8855d11ae2654281c06307422ad227fc56909fe25ec23d856908ee254c0118029070a22142b08575131601f44698063152e328a27fc57300e61af432f83f1004600a41f583850a0615642bc896108ea117c441857512de13fc2b088d100fa032c4be806305aa0e840e79337168e33bc3fc86c50eed15e610183350d7a0d542378915037215d4466455992a211bc4a6450384060cd435e807b071a15d446583550372244a1aac66507e60fc43268337a0c60bfc34d43358d7a00c403d8073112611bc4a2893b0ad211dc4a082cf871a24e2018c07b00e60d6401886bd0dba224c2818a3f08ee11bc2b4818d92b605f64b5838d132100c601889a700e605f41ac89a305a606344c88635059e51540f542cf8062269c039817d115a0d644d182d3031a264419a8a8508c625dc31a865d25d20d4445f8935066e0a24067876d00e6299c167857715150cd64d1807b00e60e344b59343103e20ac3f78fc103d64ba445f8351126a0cd422e8976866b1974067933904d701cc1c483850396156454381d107421bcc22684db272d07ae53385d30bde179c3798a8703a2402a0c6c1eb00e60d640be8031134e299c2ad8a87115a268c169818d04d62a2c1678a8506aa17bcad986d725d21a5c26d84ed117e24d44bb833705120e84067890e83d701cc1ac817d0062269c533855b150e268c169818d04d62a2c1678a8500f61bcc128857911ea16fc0f586110ba60cd2308c75310561d3c3f785470c2219ca2dfc385077e0eec43682711e0515e612882d3070a15e40f583bf07762cf43058f028af30b4c3a787530ef220ac3398389070e183c3188f771f9624d219ac5bf14ea1832167ca67039e073454385eb0de509ae039856d14cd06360be807306b215ac533417d80622bbc018899100f6261c23b895b071a11bc4b541058c962aea018c073020a05f4018818d0e32260cad985690c3a25ec2ba88d103722aec48c418d806204140be807b08de09ac0c684770bd60d9423283550bde56cc97486d70cf61a5c26d847b0aea0cd412f8337078223344b2888112be0b3c49543c1871a234c4c5888512e224bc167c2cf039e032c1d08289121d0cd6465894d12a621fc4a7892912aa0b3c0e7863d0196198c20c828906664bda0c6c26b00f6233c0c6426b80e60d641c483870ae219242ae847b0ad228fc4b388d7110e26542328fcb059e19840e7897312621064065828906660a943e6844b07421eaa018c10502fa01cc03d8031066a11bc1e0826b147e11dc2b4836484d701ec1f983eb08ca2ba497481270cf611ec23b826b0aba15a42fe426b8ba609ac4ab88cb129a254c4a789290bce18f420c8289088f515c4aa426b919e179c223838d1206234c4c5888512e209ac497444791fe23344b2888112be24ac135c2510cc2018c065826a878311dc2ba88d512ad0d964ae8993071a25b219ac073070a1c644c189010b3e25bc2ba898311a20b3c0e682510ac215a42b9897d12f6254448b83a108ea4cd444187f90ea64e6a018c10502fa00c44c18901116e15d4468825100e6260c38c8389070e15842b9897d12a2198448b84750c96220c7e580c900c624b4135c289232d00c6082817d04d615d4082817d08de09ac018856908ee01ec2b0833512c6240c45c895311a6262c232824f059e07344b880cf08320e84225847b0f9622143a8939a866b0cd41c6832e866b06dc465432f836e2332135c17d00e60e241c38a3f120e22ec2378465066a259c4b9866304d626342b8864911ae11ec7e582cf039a0944443893102de0a24321878684d701ec1c6818d88ee255a018c10502fa01ec0178023005200b423b818d113615a4018838d08de22720c6c10502fa11dc0c6832f0aea09aa197c8e316122162135c46f00f6) (ReplayFast.packedGroup 6 0x49e7f2826f04f2213443081b7109d024e07d818f02c601ec172812708de024c2b4847706ca3f9413c81928127049c23b809281331f4446988c5037a230a049c12708de03ec0b1807b01260d5412e836512da24942b8855d08ca11ec46e899b12f2223416485028127049c23780fb05ca19940c7807b1fca092c3108a61039608ec04c8a7101260c4c55581ea8477063c07d812705ca3f9403d81cb047611bc1358665049618845308aab032509ae0c780b283d707ac5de838d11c6232c131c1b5122508ee0118029146507ae46688e5036a24520e5c46f00f615c4139819390c221641c6885a8307237c4b04127930603ec0c78163024e26241728fe504f215cc42c412781f60b941db8127030615a4101866501f6058c03d83f307e20d94492864b066d060e07d818f0fb60fcc01791fb1fc9049e07d82e5031e15a40b18575024e06e44c98fe5036a09bc475412791ba3f94092c279109904160e681cf120903ee0188105122203ec4a28569128215d40dc88c881f700c408289110c7e0a1c0b1894b00e60e1c1c28a67128e0b3449f812501f624f42cf845b08ce22cc15c887d0dae499414d85ef150e1d8c43d86f281f701cc018816312960414488863f14ce251c166893f024a3f5c49386830326049c57181830bde03ec379833b13724072093c1930062251c039818f020a244431f8a67059a24fc0928127150a01ec459847112760e344a0855b150e0e843fd87c50ce5064e018818f02c6252c08289110c7e251c166893f024a3f5c093915f1276064c28941998296384a0c9c4c90651049e2318513127a12cc236893b05364bec3e08768824b00c4039893f020a244431f81631296136c27684f3127a22cc067812510fa049c54281990f4e064a0ccc031128e0b3437887c6832711b449d41278062251c14382cd024e249c0c987cd105249c20c9c031128e033c32e807314ce058c4a5844d0742250c98685e704d5049e0678031128e19740398a6702c6252c1c483870d2e3f2c1a895b30ba6179c3798a87068207443b782a50fea1f3480587a71282195449d41258062058c4a58947127e13b449e84f31166033c26d810512220b342388fef127504160b180311296199c1c48387051e04144a38633127e064c44c812720c63f2c33d8927033224f40e584db09e622cc09282f1019e05b43be887d0f9211c43d3893a839700c40b1894b031e04144a38633127e064c2d781cb02c222ca0e5c3870712058c018894b024e3f2c0c78105128e18cc49f819311320fc41f2813f024a05b443e847109ae144a0ccc3870712058c018894b024e3f2c08289470c6624fc0c98899070a167c23388b3024a05b443e41278062063c08289470c6601cc49f81931132058c4a5807b07e20f9430e86590cae049c49d84d7128222cc25c838d150a118c289893d09b64bca0c9c03100e6058c4a581991276064c5428463127a072c30e8657024e250445980cf0062251c0398a6702c6252c2bb8a8b05ae19cc7f7881f09b61fbc0f586d08397251c5428463127a1974533828f0cce0e241c390631f9619ec49382890a6615dc2b1894115162a1c28a82d715924dba0c9c0310332064c49d419987060e1c26483a2832700c40b1894b00f60fcc1c4802f070e0e344a086571f9608ea082c031128a01ec2b48573020a06644a0418f8062064c0c7893e83330b3c49d418f8062064c13181930062063c237893b0c7a119449e816b00f60fc41f2889909ae12e4278893b08320e1443e8e59085e1f0c23b872912720eec0704193831e0fc41f2834708de064c0cd84d703960664315850f1f69072e0b1886e83330dac0c9802d08de06640cd818905ca1994014846501ae0b0c0e584ff10aa2afc19e44ff87e600bc180929906a10cf601683f102260cf44578895122a03fc2f2433d851200b41f8811309fe142425c8881116a0cf44af45099c3a03fc42544ff8512223c438889f067b0cf416580c9022a198c7c444fd8406260a1a3c983068e0c5c0c78765060215a41b9816307e600bc105821f0ae601ec9b18364868f063c2b4816307e600bc10482ff09f223dc49281bd1325063e0c784fd0a120d1c0b184ff106d142613c8a4689fb063c039803114ce13f43048ae289fb00c41a3893f09fa058c01885eb1295063e0b18031031e252c49f85090bd7143c7eb45098062063c49f8509030e215a284c031031e0d1c49f84fd82d60494131c19110ad049601888b3124e1a0c49f889905e203fc3be87810e66049425c893b108a0cf414481630062252c0398a6704c64b8a0c7c073068e05ac0b1802f004600a4016818f023613fc550898327060d2c0c28a59116e220c27c892d05121a0c19e8bad09fa1df426d92e328ca49942f7897d03a2240227fc18f02d606240cd819910d2212c437884709fe13e442a44ff81920d2c43482890d060cf417885ed0efa136c971946524ca17bc43181d110a1063e0c78193033621220c7c02f004600a401688a1031e4e0a1a3c031128e0d1c4c244f987e600bc34b8301066b56cc1024163806201cc35e8335154223a427f86db128e14240b18347833621aa0b1c0730db616fc0b1834512420ddc180863911e5058e03986db124219f432f83f307e200bc0168933067e16fc4218317114e045c0b188d905c21f6c1054163855a18fc16483471212)))) (q (q (ReplayFast.packedGroup 6 0x254c223842f0b8218342c085e712ba1b7c18c8938885f232c2178952888f024c138842f836e238a0e6c8cb0126080c1c48023070e00a4332847b0ad211942ac806f10fe01f44a9894f0c82256c16a80cb0cc610643238a930c5e257433d869112520a2419f8379127210bc13488fd039a50b47bb442f80de256c3328203214601bc4ad866504060e241c386470c5e1a4449482890cf615a44a9860d0ba61584223437981260f940118279033602ec18d8319013d08e611c857512b108e62b2809304ee080c037895b067a254c11c893903360b8454783770c1a0aec85142398c6a01bc4ad807303ba08e4049827704060b4c36f867312ba207c7df8a930fde23f432981d11226402c0de85d311c61704306433d8c9e119a0c9c37912d1024e434885f067a064c42d88690406024c3288a93085e2914039433d88de0cf21bcc959071a263a0c9c42700f6113442f84c908f60de40c944c9889a217c264846509e20de4213842f00f601cc4308365071a1b7c4ac44f190be024c1c383850d16400a1bcc42f00e6281443480930c9e0de2264c44d084e21a442f833d09091136217885f08ee11e422682d105a62222226c093089a13243278860899310bc434807309921b7c2b5898e899321a41018093152615ac4c944a38c9e194c48d444d90d2080c04984a310d613242268a92899301cc21786df10dd128e43586410a950ce614786530c5d0cce19c8333126d119e1c483830b7a150a226c65310a510be217885686f30de4437442f9072024a1f0c383070e11021d1c64715250e861c1838706ab131c3f443478ca20d1a1a8c65115250d261dd8cf6868f0e0c1c384cd08810cf603d856908ee064a19dc0c90d290cde1dd83b919b10bfe2fa820a85cf0e241c3828f2aa107561c4838503a90b8e1c3838501aa116a16cc2d905a2251a018c03100de25220b1c06f02c6269a16bc14920290346068901682bf128c0af42cf87ea4912164c59b14550ae601c92fc853708a484342878c8a0a6a13ac2cb053509be33382e684d70b947f242678a16204a131c3fb24510986204855680df1a74037425d8042447a11dc28d243507ae01c93088397021c1f0418f894650120afc6292485049e6339070820b0fa48ed40fb86fa51a2049c86d00df0414039809300de260c55080fb031e0fcc017812711220d44104412780de20da082c0fb00de260c0c783f107ca00b418b84f7114213545388301022e11a2037c06f08f2041407d818f02c6049c0af888d03d6072c47b823b068a0bfc1bb892505c206d446e423b82c6063c07d812702be223442181cb827e0c5c1808793115603fc49b415f824e04fc08280fb031e057c18b84f706021e4c423885501fe21220afc18f01f60414037815f03962be20afc73504de09e4426884f0ad606dc4304127820a03ec0c7812702be1cd42d78313047609bc13c884d109e06d4429423b8b5e072c181955682bf01bc08280fb031e058c46081eb06920ddc17082db11ba24942b581b91325049e08280fb031e058c09388c1069207ac156815e83d709e44374127820a03ec0c7812709f2072caab412784f2212c30492e8820b01bc07d818f02c62684082891f05fe0c4c49888a50b5e11e444380ff117613ccb0940ff82da03fc709410580de041423c8886820b04140f5412587e600bc093406f80de04940f5c0931339049e1368204824b03ec0b1809300de26841c483850c66049409388d705ae19cc40f877903d6482448341eb90d209b447881b51f8e247c17f8930824f03ec0c78163134200c43198957024a092c09383f3005e09848fd412787120e141718ae1110e1a3c0e681cf120e17d44ca412581f6058c4d0834b031e0ddc17182db110e247c082c23b24e101be04980fb031e058c03d820300de0b8413a87350aca09841bb89a5133624341a483450c22197431981d1118224dc2b683650cb22494166930d03d501be04980fb031e049c037810511b204943198fe5058a0b8c16d887304ba2312082c10510b209e406f8fe511c60b6c13141058ab60d2c333820300f600bc014826705c6119c3ed8fe503b6092c13c82c301a221ac3198471020a09ac7e089ac84d73fac1dd885d10961fec42d42678ab6099c2df83f3005e3f940e582db124206d455288f284cf008c014807d0c660b5c13381cd04d63f9416d82870ce620847ec80b9022a214a143c2db10f206d443a84f7108d09ae12582790d1e211a133c63304d6092c1338877120a073c347426b85ae18cc7f282db039623e412e887683973f9415585ef179901be093809301f6063c0b18073134a23ec46e863305ae01bc49281cb121a1f6c171888d04bb19cc11dc8211fb204520e5c163024e01cc04988fb11ba01bc49289a50c6603ec0c781cd03960b8c11d837704de06d447b423b85ae19741a48345118224dc23389790e4e033c99c882a839723740e680230052223403e868f049602e4437406f82c6024c4d28633040603ec0c783f307e20b6c17f86570fb61a6c308890d20c60ddc0e682c1049601bc347888c824f080c04980fb031e058c03d8073024e26941b2899311f6237431981cb0fb624340e681b9124a19642388611111a0ddc125868e83d711c444641cb9326237416d81b91249049e0e58023005203ec0c7812705c601f405c812705b629ba0e5ca4101f5) (ReplayFast.packedGroup 6 0xfcc03b90a30d720abc15d857904f22d7423493890b9501de049819b07ca008c04f80b704e605f404c407581260f9401186670d160cd403a818300ee066c18d8239013e111c05b8273013101de0c1817b0d1601dc03a8667066a0f9401181cd0d6e062c04f88a50b5e0c947eb850f08d1062e0c18f8107e200b418781190316071a0e6c6670d160cd41c483871f964e7493941c781260644265813c8317060c014807700ea05ec1db869d07ca008c04f811b099649cc1ec86770c9e071c0c58e66838f0e140c584110f6641640e38d0121c23d1a0e3c4bf092638820c5c52f1319060e03b898282ff0f6405a417d87120e0ca47407785a601d60bd809300ea09c4306830d0cb501d60bd868b005201d432386bb064611cc23b84d080eb05ec345802901260fcc1c4802f070a05f403a8077061a0c6419189831f0205fc35d864f05fe15f20bfc66707120e1c99682b1178e49649c6862c82fb05f4049817b0172199c34583351306143c28892590d760adc154864f03f61ef20bec20d02f600a41db869d1f5e088ca268d3682f7199c355407d87b200a60c580df02fa07340498385005201f4287847b08de061c232833d02f615a412f836506aa138419c417b870a073406f846f02fa143c19e94d707e60fac226855d0ae217e44d0888711ae1b040318cac80fb037c323866504d6418c348802900fa260c0e68385067a05ec0be80df012615d42b4856102fe06140c1417f82fe067c235838c82ff05ac049817f05c6220c4b7892d12fa23444c4806305aa198c0658ac105120cfc0e7878a80fb037c0e683eb1586117c470402981be008c014826d00fa15d42b881c705c2037a0e3c0df004600a413681c700f909b6079817c84d705f406f81cd070a188427880f30496080c15982b107e6008c01483eb00fa159c2fc8c3a831705ec06f81bf0c8e05f433281cd070a1a2c5498335056218842789259049603cc26d850f16660c64101816b070a067c2cf8973110e184c48f417b81be05f4049819105be05f4049819102f6062c06f81bf0c8e07341f8802300520fac1c2826b00fa13c45498505067a060e1c6845f030509ae06f81c78aea260a0dfc03102fa024c0cd806f130d05f606f809300de05f40b1803104d609e44cf417d82fa037c04983f3005e0c8c0df82e5104506fe0be832301be191c1f983e5069206fc34583a30b9609b426686ba837f037c1a482e70aea15841a4817d0646073406f8647065a19941c483870afe080c3178691068e071c0df8333053e1194265851309b60f041978962868f0d1c0be434982fa0c8c06f866515564174851433d867a0ee41df8cee867b0d2479f432d81be11d423d81bf05bf15a44c1426d81be07341d18aab119d06fe0c181cc82fb01cc0be82030c4208e46018363128905f613680df02fa191c0df8665039a024c1f8838900460e1c014802d0c5e1a4408b86b115560b7c17383250aea09c405c807d08ea11ec0c142e781be260c170c46f08990b7e06f8647039a0f940118319013e0f84173426d81be1b4c0bec0df0cca024c0be8163006209ac11c827914c105f60df80df039a024c1c4838700de058c018826b04da2aac196817d0c963f2a0dfc0df01260fcc01782df037e058c01888c704d506fe06f8665051e0e241c3864d0c5e1a440df4193825e45aa06fc19301be024c1c4838300e6058c327833d1506260c0cd8239074209cc170857905760de21d0c0df00e60cf454189830126066c11c819302c653b4327838907060de6851854284730a9c1588238867b064c06f833d02c50d4645588a70dbe2262143c23303ab00f48ae419381be064c1d084f883270d4414380df01260fcc1f5819303360de42c281d5146217fa0c9c3510126064c0ca8093130609e405c419383260a1c3288383070e11049e682870f42260a1a8c193050e13cc3288383070e0d44264809289f310b403944f383260a1c3288389070e13cc1c1932d08810e860c983a1050d13de541807289e7064c143865107060e1c1a884fc899319a4b1293cc871b262445b84e112dd0d564c9897109c222e219cc38d12bd0a1e06f81628327037c0b181cd01be0d940c983f3005e0a1c3f381c6850f1b7c03941d58b0a07542bd40df86720a1c06f83550b0a024c01884c9069609cc2bc44f196925332264c03105c21612251c0f70b090d561c1838706720d5414380df089b233c0e6433981be260a19ac389070e0ce2173c46908990a1e06f8667050e1a2c17383350dde247a1a8c4c708810cd606f899c81ff01bc049819b069609b418b830114b20ab445485af126a222c07f960d117d0a1e037899f01bf024c101828704f201bc1a8844701be248c16d8fe50336261a06fc0930406111c06f83f3005e0a5c34b8334852f0a5c04980df00de23d454681b511b50d46143806f0126037c1a888f5132226cc04980df07e600bc548435181260a1c06f82d387e600bc7df8204850f080c0e6809300623efc5498351088e18c43298193038e0b4c143891512c623fc0de88e504e2170430685d30bce25940e8945520150a1e0e682d30c620e34251867310423f64143444d913a0e3445144478c9e2a4a1d1c203074600c20e6c1cd12a110be04f80b6824b024c1328125012507360e68956847318841258376839b08e446581cd12b201cc037895b067a)) (q (ReplayFast.packedGroup 6 0x6c0d98237083a040c26e8681051e127a11cc2391b9509d612583bd181630341058dd084bf38cc139860b29f238cc13a825e852f2ffc5fd8ed104f2104212fc25f04e638ac03080b30436182c01b83bd257e09dc29183911aa24b3438189b520cd09de01b86ff13a206dc501425f84ee46e412f427784be38cc1398401006e38ac1de82970822089c39785230b2a496c30583bd0f6609dc3c883911b8d0a5e13982270c1638ac1de829708260ade0428037009a0ef41be87b30f621ed43c88f7d0f3206cc37e8f8323e64f94940806903a20d04067866103ce0a943bb87cd0ff20adc2eb8771083a137422442b79dae1fac1c84297877a371c209804d006e0ef43d987b521c21e4437e8abf072201a40db81b9155d0a3e0428037077a0df43d987b11efa1e647c191f327ca4a0437f82350bae08dc06781e70eea1b241474279810a00dc02683bd06fa1ecc3d887b51efa1e6437e8f8323e64f94940806903a20d0406781e70e3a1ddc39c87f90a8e14643ba92970926054213bc023009a0ef43d887b5229209dc37e83ed081617cc345806903ba0a5a12fce2b04e600dc02683bd249a424437f85450f621ed40ee81e103ce1bf403382790c12097c1e993070b0611bc582429f844e098a12fc6090ba60ef43cc928101963df40ee825f1daa089c201925b0b2a371c7c18277229208ac345840b052f3ed413e4279877a42443d88799250201343da86fd00ce032c7be87b3249a19841be8279222e373c6038eeb1de602147c191f30bae08dc94b8775051f1c7424995c484f30ef484887b10f324a0402687b50dfa019c0658f7d0f66493433086ff06fa0a3c13c82970806182c89a852327f22fec6e380851f06175c11b8775252e0a942479466852f301c6e780e31f0647cc4e5871e851f3b44775828ba7f20a26201951284f3097c76b4277809a3df43cc80a528c64f9213ad11704e7389c9e18e2a84db12042b9848284d714bc9fc425fa8ee4fe211cd44f00f5082e02480370ead07f692093f8839b088413141c7841e40a20dfc4931c2506d6205905683670a2c14686e88347052c090917a833f195483e4195843a3eb20c6c4272675062e19b8f03077e335a0c1c589239105fe0299199000a45f20bed225208905ee25393c882c7008c84192510da9049616886431029045e1de8f9481ff047406fd1132b11026602c84092a0d025617b820a81270bdc095807da81a082a03dd0611c2501de09181a2806319ac23f4023804601ea014c0532bc1008e0118029006101d693b879b075101ce870841080df00e44e4402d88263cc4a07402980de00a4011802d134611cc01181be805b00a433680df00ea15dc016856b0d3e008c46d89910372248a016c029087619b401183f1005a0f9426a8313124601d41c4838700e62a847e5829680eb260c016c02908de11b406f402986b2008c0498029069600b4092807501fe15e403788f505b62b840da892280eb260c016c0290046024c1f8809500de00b42b48573031900b6037802307e60f9406f85770ad6173c016402fa0c20582016c8db167a23d2014c163004700a403a802d004600bc03940238636008c0168982804700a42b98077005a01d404983e5004601cc216831904f210ba03bc9e5005a01d4014809300e601dc0ca847d085901de0168983005201f4016807500ee067c0498279016901de0398093030a00be4c18573085900b6017802908ee0c7c0148075005e00b403b831509ed01de18a84770ad601cc2bb807701321b7c47981b7131d026647b81b7132500b60178099005211e4011846d062a0f9404f8075129621f449d847705b2118c49e80cb062a251c44c8653051e024c1f88389070e00b414e8309055e045c7f7932d09c211a40c388b281330c84017407791ba236436f88c8805f00bc19183f30ce100be014847900ea01dc017846d113a2254438864504ea3f644108477114e0d448f0402f80e605ec014846d005e1a4433d807700ea0e140c1809908ee05f40bf818b1c7658146d4418b812609c41924183812638f41928271013105ee014846d005e1a4433d807700ea024c0c5807308ee05f40bf818302f60d8c0c38e2c831700a4236802f0d2219ec03b807501260e1423b807302fa05fc0bd818703060d8c71596051b4d060e4a3891110fa18dc16684fb04e905fe0bf89471222249c43e863705e24e7c13a417f944a05fc36f8925159a22320bfc92112661914277417b917a22cc36f88c0813311dc541402f8132024c017817b040605fc5e38bb10c5a061c183417f840622920bdc02f00ee01d4049817b00e62a0c03e832504e2279405a417d92da25a436f893a805f01cc148817b00ee01d404983f3005e2a0c0be8271036505f603a829102f601dc541802902fa0f94011809f005205fc049417d83fa17040c5409980ee01d4014809307e200b4a08811702261a440c3817b013207f40be8183044201cc541818b8c1a158c5244183816e024a0bec17b012609c427b409987ca008c04f83f1282200b408b869102f6024c089818700ee01d40398a8302fa02dc30d809304ee119c04c417d80ee01d403983f1282200b408b869102f62a0c1f28023013e024c089818720c6193c05b8277013105ee332864720c501de1f8802d00ee0c1408b407787ca008c049819b0632027c11c8029076e) (q (ReplayFast.packedGroup 6 0xf6408a859b043e4cbc0bc8d3a822b2d5c5ad90591a4e076409e8493065a12fc2c88fdd0dee1bd469d881f2932525408a8a6d157e297a1b4c3d90c5a122424285130cd64f5219dc3b924ee1ecc3c883910a52148c1c787b10f323df41be833b17722ed46d4808500a657949ab8f8309b2545c1d3433ba4ee1eec3a287b90f5a0adc020840300c2166c110916b0b9e046c34e8db906c652640ba833b0dcd0a867228db7047349dc3d887991efa0ee402995e51fb63e0c26c8239074d09b6738826d1c7d09ce28989ec84db0adc6d8417984560d8c8b181b704b1054e01f807b04e60ee493b87b30f220e3c214842b0722148c3dd87450f721eb4294826d195a2cd45988c6b193e0adc201859b0442173c34e8caf06c61b9437386c30d7e1b0430c86f70e7a207c3399495054205e4a24811f02a509b61dc807b24ee1ecc3c8838f084e0e4429187b50dfa1ec43cc87b90f5a416437f924d2bf24a047cb81e7036e198406c80db08860da42018bb523da166c11085cb0b9e09b434e8e4709b612fc7f781710dcd0da61dc92770f621e6494080bb043e110c21389d1138e09b42b984db1fde274a196c087242109b6289826c84e749dc3da86fd194e3e5c71f40e788160d2a03dce2b065a01ec30480e704e60f5c0fb94ed008618b4a6794d1004e0da44204333841a0db484682f3004e0cca065c2f9041101ee06589f500f5032e07383a101950ce617c820680f7039c065807b065a2d941eb81f7008618b419c823f07c2284a19cc07b01ce032c88d8d571ab2404c6aa837d067208341d143e183ee09a411e823f21110e8e88d8d570b12356c20a86a50f661ec4810944f0b62384c291932f07d23f7a065c0cb00f631bc1d189f5199d0e8e196911701cd0cb61d1832d0196330c073911b13ea3b2a1eec13f0456432a1e0d327099d0e8e9c3832c8743446c7194023804646aa1c6c02318350e26011955c870f008c8a04385804620f21c1c02320a50de6011917686cb008c81e435580461a321a8c02324a90d2e01191ca8693008c8ca434780463e6219fc0231f410cf601183f68673356c19bc7ff292d039e073832d2a8a38a219ac22b26d1039e0738e28866707dc846802110810c1e35c833281cf0cb41dc8faf1c660cb418380e70d7238a4199c333041a54da199d00f065f1ecc93b40e7865e3b0410789b501cd0cbe01e81c71c4d0cb603d8d2885e3008ca1e42e7804e44b216dc595077249dc9fc87b10a46443c8a4407b80f60b6c0658401237a327216dc07b05b6404c03d82f105b601148f28e131f6e046c0658c8726a20b9c20987b10b4220ccac08ccc85cf032c6638c8700a60b6c03d935119860bfc66842db9c560b6c173407b85e2065403d42e7865e38ca03dc2e705e209cc797807a85cf0bc4139807b1b4e38ac02091d3010a0b9c1118071025e384c2498333065a4e42199ce1306fa0ee47198e35059b551c209407b9c56389c03d832f059901ee139807b1c4d0cbe1398041223e0bc617880ad04e506c61dc837d24ee4fe43d981b100350bc617880b9060701049bc42ff84664972178ce2701720c0c03d82ff05e10c3e00c83dd0e9a071217fce2f20c2384c249821d0a0e046c1eb9307084e567a178c2cd1d9e3b7c178821105fd0b368308e131b4e0b3416dc307287e38a2166c5d31daa0ee417092770f623df43cc803f28ba47cc7c184d9074e4fe411cc0e9045a3f8c805407b86060b3411c82db010a01ec7708edf061e0cbc9ac430f8f62104c1db82df861e3dc203dc07b059a0b6c249808505be38d216dcdc91ba2373c03d837d07fa3f7c291821129b508e618182cd04720b6c76f90611dc23b3c1bd94351c250b6e16d832f892601ea16dc08505b61c3c7be87b124ee0cb676a80fb1dad0b6e41a82da847337246e88dc71b9e0df493b82390f610b367768eeb059a0ff4190c30f1fbd0c0e88d804122d604bc709811b0452100c1818e2f1c56124c043837d0c0a0c4e50f8414860738ac6d3830706050c3e291821129d50c1e1dc8e288607547430f42cd859a3b7217fc52f27963b8a178cedd05cf3b446218eea85cb12a480342e39ef21c3a170c14b2c090b7e41a870f01f638ca16dced718863bca16cc5d50ee90b4e87c90c2859b3b446e58eed056f580c41a427381963272135c027299d097e12e8b228197032c12f8e2b077a54d469440cb84e6032c135822321e24b92135c2730196182412f80371c560ef413583fd008a088c28382b706da0c0ca504279806e01341be8278856f18b45d08297a1d60be41b642798f6206cc3d882790f3219849f2426b806e0ef414b826b1b8d0a5e2e983bd052e00dc1de826a84eb19a4a5c40cb84be00dc1398e2b009a0ef41be82cd09660adc13a8fb10826552c99586ff249a1ecc3d887b5035e07840f386611efa1e6437e928100ce032c169808524ba47cc07d81b30dd208dc20e810309ba1a0424f42d3a372371a15bc3bd041a50fc20992e5008a0adc6e342cd84be00dc1398e2b009a0ef41be82cd04ea104caa5932b0dfe49343d987b10f6a18ec29381e103ce19843cc86fd2502019c06582d3010a497407d81b3046e10747c542d386fa08e2166c037009a0ef41be82750b12104c37f924d0f661ec43da81e103ce06dc0d6866120423df43cc86fd0b624a0403380cb0472021492e91f301f6) (ReplayFast.packedGroup 6 0x577407d8b6b1a7a31c42458043088d112663f8b8f1a96010c2568447937e0bdcaf844418a4629321b4cc4300a6435c1b48d772bba578420a8d5d1ae61ec42568f7d23e63e0c217c13f0456108e10b82f7268903be12085a30086570c30483d7036a1b348849033081617f48c885530aba1b3c077848509da12221fbd1f31f0604fc115811994460462122d07f0412091c122842287e701cc06d8d0e87530bdc10b932f04120f847c94369988634fa136c07301b634ca06bc07301b634da061d3db01de03dc22a80c301ad05b631680ef27b615c41b440db80f6036c0b6826d07e60fdc83083d7260e0ff47ef8523075246fc70a8427082a08443d993bf085b046cad143f787e605b406d807b20c20f5c9838427082a1ecc82c94391b490fce136816d07e601ec05d906107ed108e07794c087ef01ec02990d71c2d01c6056807087e7310c6d5426d82da036c03d8db507e609b21d4c4172a460ea21f9c3d720c24c1c2138e21075356248e6943887474b1caf6426d80f605b41368db480e3088c097807084db394405dc4150f623df49ab8f830f32014caf0808506fa0ee406e803f00ea503c1d38529036619840e887a71f1a1f2c24887f50176488a0b6c0db00f636c4737816d07fa46f471f83fd1fbe14fc29b852307ae4c1c029862d042257848118e71074639b42d0840b069609b21d1c0532bc20ff41d184150f623df4ac490611d650e8e2ad85a10a7e14dc205837906960cf4211826f2152180c6328bef04560d8c0a0875a852f102c1c1834b1f4505b67378c431c99036e03d80db07460ea40a3816d052e0fc683b812f01723eda14bc05321ae18b414b8cc12bba10543d88f7d1f0608ac659821916720fae02283fd07a643ac98385a5172d0a5e02990d7167201141fe862d043a3eb414b80b882db01ec02990d720c232d20a3d0910f623df47c1879927ca074433083bd25021ed437e87b320b248840a2814700a65794042837d006e4ad48bc81b303ce05b48cd43a98746036c1d48c82832b02e40ca43a58cc2198c1d243e5aa8250e21d4c37d0c5a0ef484887b320b236d46d583a907ca0b3483b8da487cb36dc5ce95fd07a636cc9838db9084e42721d4d3c31b510e8e03d8db1194e39bc1d0c33b21210d5620592bd208d0cee1de80532bca00dc042837d0f621ed47be879903661bf47c1935726624f9494092b50cc207440f387770ff21f3c2248615083a573c2a343158dfa518206dc07b077249dc3d987b10f223df43cc8315010a014caf28fdb1f064d5c26c83a7028e074433080db279e32aa18ad2770f661e449e78db481b70df401c95f9265206cc8c780e8817716442a34073817601cc06d911b23aa34b213fc01f2415036e93b83b90c1607dc8ea83d9007e0cec0298d0e80e702ec18a80db00e631ac30583bd009a42443d887b51efa1e6437e93e50a8a00dc03481dd16be02cc68b8f83045609fa039c31524ee02ec06d80dd18d600fc3da86fd0772182c026807306aa01a423b81b7016608944e643558f6a1bf40268039226e0cea06ec3b924ee00fc81640db844e01ec305920506aa3284201837d077a013484887b30f621ed47be87990dfa4f949408661006e57e403480dd01b607846d580851fb6579499881b302da1ddc7bc87cf091e11221aac40306fa0ee493b87b30f621e447be879906aa00fc1c8838f0a4614a42e585871906021402995e526ae13641d381b30eea19842488f8c86ab49dc3da86fd0f621e643d9879107720df4316804d007201cc994928100d20e443328677084e110c0ee81b7035e148c8a5833b017a11dc473801a86771ecc3d887910f320e4485083a8862b02ec18a8d32863f102c1aa826c862b08e49028e4c8627109c8bf42398c1649dc1dc87b30f2208e2150c03907721ecc3d887b50f221e6437e932907224a049f38531233d08e601f83910373148c0a9c4030b363e7a09ec54d2b0502ee05d815300f604f488d81b91ae2345cad48415280e57843d88d3f1ae63df425691f3027e28da0dcc1b90c5a18142ca80410806446c1be822922d6442c92d811b025e14ec29a86af04720214029826d1c9e461424682e284db102c95d8f9d067908e61be8dbd010e124c189413d827a34ac0ecd3c318d505e66b88c7907a60ef44f741538176054c88d8d2d00f605e420a41b9a23639320bcc041223618b43d987b10e5a3df40bc81b9182a3754029882f230a3e0c8f98e811dfa08ac09f822116460724015802703520bec9ed80f701de48c20dcd11b1ca657746d541798f623df47998efb106a379a0a9c0bb027a105469587b50dfa045c63f95dd18d104f620a92051c721ed437e8115822e328205dc07b022a02ec1dc813d007e49dc3d987b90f221d7c1c88d2b0c0a0f6469d836315fe054c106817882a7148c0a985c882f3096c18881b915cd054e55c8315037a2b9a05dc11500f604f405d85d30772181401f815324ee1ecc3d887b50f221e6437e8391071e148c298842902f231c45b3804d00e64f94034854503ba06dc0dc94571c8e15fc350847713be273418f89fe82f300fc1dc92770f661e441c783910f6a1bf42e98f97047231a20a9c03f18f24f046b1413d807e100c1dc92770f661e445894115807e054c1dc837d00f609b493b87b30f721eec3c8875f0e8a0e441c785310a5210a4150833b1a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc0578276865f10bc1708039278238fa170c42f08aa02bc1708e2104ef089c01c92bf0722182c291827685c30cbc6da816b05c24c0a197c403044e00e495f83910a460df4197832d0b0e460222ac42f08aa298c721445580c20e2c22a44739cde4754653442f885e42940579491195510be2178c9f008202ac88f8e42885f11e423e8473085d11fe88f8e6e88e702ac2878472885f0adc2178caa88f311e423ecc83015652446da447b8156447a23cc479195211ec2018e7488f702ac020809b044239d223cc2e119360104055911f1c4107a601c804d21221bfca0793f90f621ed40f486410f321bf494087bf25ad11a6044802888ab02241cf802908aa36ac6418a631b5111560b584551942119c0b590951826303c147841288cf0214232c2790825115622a842f056e327a217c221080600fca2f842e88ab115493b93ed249a19841474455874249da217c3910a46442c656410b82162e7a1d0c08504f10cee9dc840e8473408487a90e3121507b6255833c836f0ff41bc4145a0c23a6207dd5e51ce9035e6cc911b18f501d66cf81ed18fd01ce256913a805301ec03980d701f6051403d807301ae03ec03a81b70472404c19d8c7b005231a219dc3bd08220cec68742399ae656a4af08d16836f01ec03980d701f601d431684a10816142c82381b700f64b3c68b8f7d2b1247cc69f813f208506de1fc843907a64c941cb853f003e45fc836415f87f208e20a2c07508ce34da03acc43007e0ee42e9927700ea1ecc3c883910a4634841ff85950c0a1ae42e340fb81ae01cc03d8145188634e468783a100a657842c480fb20260f4c63d87ff263903ee02995e1096603ec6ae8d73094210543d88f7d2b1247cc7c1842f1a7d051606b8d3700e6035c0a281b702be01ec316845508ca11a49db8b6f0c160ffc206913508ef4b2419f4469a76e2dbc30580ef283511561ff88350e261d0c9db8b6f0d72008c146840d1a7e35e428584eb02820d8c08d8174836f11546cf414582be035c039807b00a60ee4af284b308d2367c6cc8145056e03742858c7d1ace0f640fb89ed15462c140db827184e22ada234c053077257941ff84691b360adc06e95131ac911a603a80dd0a460adc259814507fe0ee42349183016e142c239c3d913d911a61ff918318e10a36253828c82bf057c06b8d2100e6035c233d3b71a5911969db8d5c88ab4edc6bb415f80f601cc06b815f0772348c2068d1f08221ec43d48d211a4a1b0419f848b094e139c0a18d10883f166c10f94fc851b04cc16441eda23635da0afc15f1a424edc68b415f8772142c0af8d2107b227b48ce8b0482bf136c259815f18d103be1ff814701dd035e03980d7051a07b462181bb237201ec02983a3abc2393a146c1ed1886119211cc4a1070507b603d83a30472097c20f91b9051a53bc389874303da475465041ed8292328471c8e55008207b4a1b441f877a014caf2828da3720bc472742398ba601d20ddc4010b420d4206bc0d700e608e48dc807b08ca11541d08401194246f42598e3901f71624029808506fa084411988351496408c9aa870f0e2a06ec293852d035e197c81080fb0ebe006c2da868722c60a3420f4465a37236aa231d1b91c7111568dc8e528473310c06bc07301ae08e412f43f7a3723a5a12fd1b91ca108e61d1807b0802097c8de84b3028a00fc1dc80532bca341c28583b92c0a49dc0a087b3047232fa12fc07b074601d401f82b70772014caf28f190a160ee4b02927702821ecc74582398f2248f20a2c3b900a6115206bc0730746097c0a280570c5a475411384012372182c5a2859b02a6173429a908501ae103202bc221240202e402b414584720ee403d80532bca100403a82b70b36088406e852301ae173c1fb8cdc80eb0ee402995e5007e581493b8075028a1ecc3d887911efa1e641c783911f060e9c29481d10f4e3f8c2a344498082565a12fc3a300f6118c12f82a18b36089c305938484bf0ef403080b904be4254224425f80a60a84ae486f91efa3e0c115825e88c70ef402984b308ab57940af4447a3723bfa1d1cdb5088e0e8a224d2051c71111e1dc816c87ef08844dd840d098a0e321f9c60b02a5035e28580d6874748146d542a1a40a3c02136d2352b9105b693b87b30f22036a0afc2a124ed051e35995f481df057c8a640db8d7208a4acb813b006644fa06bc4010d7204ec275407380f60fcc136807301b6035c0b68147188618b41d193f100a6435c69f8c6d16c203bcaf08d46874701cc06d83f301ae09b40b68053088e01ec0298c430892051c316845508c610543d882f71efa3e0c1fb822b07ce0e8c7ef4463abc231ea22ac4ad082a1ec4226c2f71efa0fda224c40506f257846b9444780f6435c69e8211082a11a43d990592042353486f83df29390da635281b7297505b61f9807b01ae09b403980db0c5a0da4223807b028e014c86b862d07a605b4af08c7b1a8e2e1c226416d80f6051c02990d7010a18b422a84150f661ec407d8f7d091647cc7c1813f0456118c0b684492092085ca8f444980860f4c224416d808618b45b089bf042e47ec1038b97004e06a4179816d2065118e6368b2b042e54c222ac3d30c5a31fc5c78d4b089b010c224c9bf0751111e0a384150f661ec47be91f31f0604fc11580532bc2435c22384491b35111e02990d7010a) (ReplayFast.packedGroup 6 0x5e603e817903b2093466a83bd1826303c2e9820a849b4edc99283d30a4614fc29b8e4307f210e41cb8033003e2edc1cf9253042a1c2438088051efa09341e0807b22fa552459f8cb319ba45fc1a443c188720fe4288803120d20f02126c053073e53bc891807b215e54cc65941d983b2093465041d987f210e49db83d3072e00cc9b28c2b195505e606d85d301d231c45b38b69077a082a074c0db03b101f6074807d02f210bc0ebc9f503ad10be88d81e993ea390a0ebc4791dfd03a69c3807c81af083ca62407d82f2036c1cf802901ae35746b1807d1aca102c06d911b07ae010c5b58bb701e6570c28781d71c8e10543dc87b10f5a3df41ee91f30d7a1b3c366813f0dc60a64234866d275614dc07b8a5480fb036c88d83d700862dac5db80532b86075c20a82770f62046c7be80a523e6448c2d1822b027e01f469e40d781ae036c69940d782f203a41cf802903d2035a19dc0f704fd035e5eb805301b610543d88f7d0f3202948f9822b027e035c6ba8d730b2a181407983d90816143c86585fd0a8a15341d5844304df1404243867704dd035e030911b00860f5c06b8b890a1e03ccae185a308fd07a65eb839f0052014c04285d301b60df419d83b7082a1ecc3d892971efa161c05291f3224608ac09f81e91aea403469f41e9a2362e240f48d4886771234029808508220cec3d987b120b23df43cc80a509b20e9c11684830a321114307867f0a8e12ec3f88ff3086103a61cf802902f210bc07443dd80a63df43cc80a507ba47ca217c3b7085e16842d3805301b6121420a87b30f623df43cc80a523e608ac09f84cd080a35cc10880f30816143c865890b07061b3c21389c50901133610884c5882a1ecc9e5890b031b148c0c6448581b634ea23fd0cb0d9a11a2217c3b701b610543d99059085e427421382112796148c99d8d2c885f10543d88f7d23e604fc02980a50456448c1be80850f664a5c2c383b701b635e45c98b951a9a07a62d1812b00fb01f417e910900860e5c99d83e703d242a214cc3e7095242a47ef40e982f2036c1cf802908261ecc82c87b90f5a1ec47be91f30f320e9c10880cf09b219843a3902100a64974117822d05322db407983d91af2242c9e590df074203a420c85270b1a1f1c00387ce8533084420987b11efa47cc3cc83a7019e13643d9805324ba08b41cf802902d6174c06d837d053210bc196858b0a8e1fdc3e687a7121634ea14cc3d708261ec47be91f30f320e9c06784d90cc21ee43d687b30e8e4164029925d045e08b41cf8029010a174c06d833b088a162c2c685470fe21fe40038b9101e60e82003c2110fc21ddc14c852d03c6001a1d0c6a50886427427084270dc619b4242417982f20e8464f43f787f614f4868914707290e869c3844702f305e401a83bd07ee174c1d0824d1e2a3beca40826287430ef420895710741093601a83bd2692424481487b1049a4ab20bcc3f701b602d423f8d930c0a05e2233c3bd08cd11fe1cf802902d602142e98279212111f60768469a2124fa21fbc3f7088e285464f4463a2120e52223c0db18d50fde1de8a6501b64f0c69543518d72489a14bd0f1238107a6062811281b702241cf802905c207a406d83b9077a328213bc48d20f6105212fc3fd026a45ba11cc53d192907a6044839f092200a20d6c129015e3eda0b6d0a51955056617e815881b741840b680da822b006c0d681af2655036e11c839f00f604dc200956f01b608e42318c43022a05b61cf816b08d104561cf807b047204547dc838b01b6111c7dc90972bc504561cf807b01b608e408a8239026e036c200816d2ade390a08ace5122ce38e206dc39f08d208e48dc8239212e05ac25980db08261ed437e81e90229036e06d8239212e310c65040db8472036c12f838b07ee08e413b825f81b608e484b825f197e298c74b425f847204dc06d825f22d608840b6803317a618140f28dbd0e1a3a6212fc23901b6425c0b68cb481b708e406d838b04be09de84b824b2bc505b60b6823881b708e484b80db246a11f206dc239212e09dc06d8cab212a39ea06dc59b01b509de11c9097080216841a880db1956394473a803903ca582206dc239026e425c8b58221004208141158f830e1e1c443c886fd01b6045211cc089073e00a423f8277098a08e470e958717a22f3c0558fad041a046c1fe84130f623f7c1eb85230a7e14dc9838db129d620cc73882971cd911fe13b84c50156011411c847e898b09dc86982391c7e4f0c653427784ee393411cc089073e08e4014432f85d60db211cc32f21a608e2197c089073e00a413b8e170472131413b808706fa394416684cd065e3282266c16b08ca36aa264c2eb0391131611c8089073e00a424fc0af2921124609a95a2891f04d48b544839efa1e647c184d9045a14642a387f30b2508e6044839f047200a223ec117190508e611c827708fa02ac4fb8daa88fb08e46d482392786320a11cc089073e00a4170823888f3446c71c423982d6014c13b837d08f208e423e82cd24ba08cc70a447d82d6119a11ccca1193e0ff4022821108261ecc11c8cae88f309dc23c8467082649343d886611efa433c5da828e88f3328422ad205195509de044839f0052310c13b442fa3e63e0c26c83a7068207440678151248e1ce2197c04125a50b8602080ab267909de1708e6f065e)) (q (ReplayFast.packedGroup 6 0x4d2c3d987b1046e08d40f38f7d0f3247cc94080cf054a1cec0a88103022909e60e480dd049b02141de837d249a42443d88f7d0f323e0c8f992810bae137491141c9806209320d3d1171ae505b61b4949681fb090488e40dd80ea0e7c018802901b64294635403180ea2fcc03a81c901ba00c401d816d077a2cdca90821504f2445c59b83bd18ba317c07e416d839201d406e803100760e7c3b5821502da01ec8be8be3042a0f4c1258621034e446c0218c611d6a26fc19983a882db445c0b642c781da4fa20dac5a10b4618241e9824b0c4251fc287840b036a17f436686cf0aa611f215bd0c70bf9072606e803103920ef459b8e4d04f3104c1de80530076020c1be87b104f21e640d9953d051d072603a80dd006200ec15b82c70ed6083412586211942182c1cf81f7214a0f64a76807b246e1c047be8f83045644b40e4827d004e00840d4834527b50b1e4fa82b700760e7c67290a517c601ea15bc03b01b6338c85281d9a51617a404541a7a22e340206ec0751b56037488b81a724a636d20d3c3bd204d037603a80311b56037412586210076069c305911b0a7a46241fd8c91165e109c8a185c729c248dc34e8fa6834f01d40188dab01ba069c0d8c03b17c5069e4fa8e0281bb0e7c03d9117214a02ee4fa8c9480f307dc305821b048244b41b6827d004e00841a28840806300c403a876b042a0834316839f00f600ec03c8b3722fa037405d81a707fe0d420d3c21518620ccc67240dd87f24edc809843907a632fc1cb801f26e502ee01d917d166e0854106839f27d602ea066c477234502ee1068c3119ca3a5c0fb83d926e64d3c00f83e12b6101e603c93b71b6901e6a7d8dea806302ec01880750c16548410683ff0a2204e403c40bb806201d488b80cd00e900c603a80bb07a600c205dc07501ba02ea07ec4130dfe4c143d880e99efa543206ec3b70062033202ac609049618840fb804329da0152018c24b0c4200c2066c3bd214a328205dc03b2b5a40a203ac0dd01d2069c06e8075073e076415b80cd00f602ec71f40cd80ea02840ec816b2c0e54dc029803d01060ee41be93ff24ee51740d885290a621ec420d8f7d0f323e0c8f984d903a203341a080fd0cc21c6c37587f90c321cdc805949302a10ade1dc830683b303746d441a780ea03741dc86ed1c85037603a81d901b6298c635807501ba069c1068431078249dc3d887991efa1ee43d683b9007e503c2988529056e076406d837d1a1e02140298f8323e613641d381b3045a093c33084190a8e1fc43fb87e10f9a0b1c6ca8da30d42280437242c78c0a0b6a0d3c43100ea49dc3d887991efa1ee43af87b30e8e0ee401f80dd0a520adc1be8447010a014c7c191f309b20e9c0d9822b045a08bc33080cf0a8e1fe43bb81e304b60b1c0e081a726b9111e2188075056e07641dc80db1a4618141ec821f157110c603a83b9287e076406d8d36878301d406e852324ee1ec415b83b9287e0e7c0ec80290782107c10687991efa0ee406d8d9f1a42014c7c191f3074e08ac09f8443269e42646a491231b310f0603a92770f621e647be87b90ebe0ee401f80dd0a52148c15b943f03b2036c1be83c1010a014c7c191f309b20e9c0d9822d045e19842a380cf0ff21ddc0f1825b06c2107c6d043c183b2093215bc07503b20adc126c0db1a1d07662b7807480fb00f40e3407580ea01f4074c0db1a5501f603a807d1c8a01d40ec824d01d200ec1cf83c100f610be5f18e3e878327d472191890a7a38fc1e0842f0076104c3d987032afe3904a568e14885f0ef464f43c1884e0fec5db848d193e55245dd83bd041a450c20785cf0f661a7482c84ba849b03a403a842e83b307640748075264a4edc2918e43042a4cac64f41d9a02603a671c8075a70e01f403a80db1aee036caee8d1680eb01d480980e8822f404c63f4075878201f406d81d900ea36546c98d1d106a446c3888c790dfa045a03ac39f005205ac03e80db049a018421895dd00e9093606d824d2bba036c233807483b3036c0ec8d3307ae084426280db1a4a0f5c10884c500a6111c23fd2ff1f35111e06d8da283b34f0c10880db18fe31e419b8c8080fb076403e8daa8473148c25141d983b201f42238da907a60fe421c839700664c948099365185608e223cc3d3006310e499285370a7e144401890690272416a223c1d900fa27d42238ddb17ae0f4c23c8ddf0b2a18148c483fb0a7a434421e8399004204f418f8ddc88f30f4c246803b1c861654302826307ee08348d487d8888f4e1c0ec42fb806a52220ecc07d01b6345c0ec807d05f6036c68a42fba026036c126d3c318d1076603e80db1a2e036c68a83d301b607645eb843105f609342ca860523120fec29e90d1087a0e64010813d063e347a218d11b1a410bee1e980db049a16543028d1d091a1edc1fb424d81b64f0c63e41d987a6036c10893c3088e34742628d2482f30934380407d82f201f480982fb086207649c38efd05e23bfa0ecd0131c72014c1cf81d90693578403d41d997ae0f6480980f30a224f340ec85950c0a0d220ecc05326ea1c047be91f3224604fc0ec8e96886327d417dc07d05f605e21e0c0db1a590d261ff85110d7204e489485c685f7036c8098d2c849b102c0298f7d0f3202948f9822b027e17f4864909883b3129c0968fbb2856055413f82fb01ed) (q (ReplayFast.packedGroup 6 0x1c1c3eb823704ea00c46f142758816562c38387d70e023df424981210c0e0edc01d85a717ae1654024917b02823dd403d822b04ea17f42ff86cf0d9a154c2a690bb058d08de790823721a111f674780311d41119e2d38bd719de00c466f44318b4e2f5c218846708ef3bdc78386050061119e23390272b15119e88b8e8e8863337c88b8cd687ef03ac1fb843119da55a478244318076119c1df92ed1f5e40a43da94e51bad0fde075859507ee3c1488a8f1e87ef03ac01d8431076e119c1fb8dd71d064ae40d143f7891a16543038e192b160484380870710661f5c1fb8de288cf32dc9878c8c8863103c81487b3041a1c0cabf82631d1d01d607580751c763ebc1df80eb194501d607585950862119c77b80751e0d119e07591171c910b1e28782c6886303ac01d859508ce3c1477b848d0c0a10c2233c0eb08ce11da23dc04900ed11de88b8f1e88cf03ac724848d0c0e00ec2ca8431886240a404683b70e0e1f5c1fb4431841a098a1a2c14b2bad09161df837b006e0124042840f2bae1ecc3da814d029e1e4437e932907224ad421481e703c206bc90e4079a4f201e207ec7410e7e1cb47be929c80f30b6c0758dad00f20104acb807901fa169c5eb83450c0a01ec07583bd04890d1620186050b2a102c95d833d095208a40ff42458a26058423b8a9480f303ac6d680fd01d601ec2d38bd7223618142ca83d900f200ec21880b7043e4e14233840b25760d1412282eb01ae3bdc7828e83252640449a34467843e01ec2d38bd701d6119c10789d088ef05040a48ea088cf306477b8f07068a4bd4741407987b203ac03d85a717ae18142ca8b7700f202dc10f9385068a35f4a038d4088cb412c20a4447987a501c5f4441d9e0a501c74143c19e0a105c74140fda24249e407e43698456132218fc14b13f50c1e41992ce81fb03ac07e8e5685b703ac72b40fd81d603f469793871c7503f605880fc85af1ecc82c94b6853f1ae49d440cb843e032a13cc4b12a01073610f92a306d103ae0148daf01d6073414f8029093e392c0758403039a089c91386070e5e193c12586210b2a14d418f852323aa00a416b40eb85b607349f880eb039a08941318029088d03ae07581cd0b2a181ca0d830700523b945f38ea881d707342ca860728360894131802927ee1074232846701d61c0413c80352afe0f02233c1cd06e60894303824106da53447eb90570bf6157ca7b44659e5229fc67a4447888e379453f8c8e888f092c31084318c0e07dc1ec94ed00f110766f28faf0776528a152c65122121a44a53426f80a60a92075c7991efa0734303859508164aec125862100a645248f98f83076e04fc11585fd240e15142a9854d0d9e0eac221850f01da09ba040c0eb01010f067488faf0776429465c41cd878207320ffc0e7200e442a09ec4a707fe1444096923f22521354219843b22161ab431781ff02791066114938487c308845e943c18c0a165496f4199829206621dcd4870df50ea65e58bc70c5d03a655394af01d21c021cac15d1011073601481cd1cc50cce07b93da839b073419983a900a618142ca802917962f1c71e8e4b07f6098c88d853d21a20834652904d0e021c147be86fd1f0608ac2d195c9076e0e641ca802120ca44221d4c0291c7a073401483a9224e32921d4c029039a0ccc5e38bcb007a014c3028595041e4dd48ae870104563df48f9813f07b20f0470d8307224603cc732840b0a1e17f490383a90772153427a826e87830ccc8f9813f0052073480683d9178e2f2c04480b7068908de34e952d098107360148e6306660f0416d8605005238f46528237039a392a11bc1e500a608da1e0c33305b601040148e3d077a386c1e0847b1c590f06014811f028256243898743286e39aa1dec04103250ee6205833c8753102c30283e72c3e202428093ab0d9a113c07b90070afe16142a9947086d3087c1a3910b06a312bc2589006868f04ac16443458b2a087c17b8244846f0eec0dc8236866700a46d74315aafe48dc7094307805238b40bf8e1a85b700a469842d79cca329416b8e2c854b0504169428f891e02e488f4279997249fc670424d8a820cf211bc0390f2e0e420f6c48d286507461fc8378839309fc7dd41a7824639ba0b1c1231ce1054619b8d24822f16640f641038b36040a08acff702c617e2081c21f265d037668e90131a2d036e6ca81171aed01d61fd834680d33bfc1468e80809b4dd471c40318a7a0fec1e983990042462421e8595027a0c7c868402982a2072401480dd010a136c01b804d077a0df418a806700d2079c0f09091249a1ecc3d886611efa1e640d98f8323e64a0411b85d701921dd420e918c805300c406e81c9005201d406d8d3480eb021401b804d077a0df495f839100ea3df43cc81b31f0647cc98f928124ee053c0a6866103a213743d987b50eea1bf42eb80692016079c8864075877a4b42014c1c9010a03741de839f006200a40b580db020601d46c8846501b62e145c0828f082901d606e8075049a0452081c10302a3072406e8075022b092c0428037009a0ef41be924d212219843d881b30415040e1cf8031005201d406d8103034e0e7c2e9840d01b60ffc30585d3276e14446bc86c116421b440f984a50679040e0e4808501ba00dc02683bd073e00c4014816b01b60df413c8d9917022e14a18841324ba) (ReplayFast.packedGroup 6 0xb4439144a5806234e401f80d71c8909b61df804904da3912183c1ef082a1ecc38183071dfa4dd46b943078b4e2f5ca818bbf095e20942529409060e345a257c21f0955129641294091a7d07be24f81ee83fb0efc0fe44a3a1f64132122c0311cd1033610d80cc83df07bc1ff86b902720894a1190f683df429425284a30489016e02d81ee895704ac13c44a9a5d60d469bf94f284f309e41644245844a092c310824517964a8c1a383512269129672584a38946089425284a9095631a463d8c79082a1b0424687b10f5253cc2738a3d18d912ae01f802900620efc20993f90f6a148c2e48ff50956347c6bf94e5079a2ae2255c3bf08261ed401486c1161e2b4ca7283cd1a3112a601f9569082a50243d987b102361c0c7be87a90952326c93f8cff29e63242254c22504961884951940105924d3489a813f096212bc1159007014e2cba252c03117ba12946918c7f171a365409e8d9a894b00c4ab48cac894710543d88f7d094631cc68b8d7325d63ff451e8d3e894710543d88f7d007650246d58ca1044a046c7ba822b269a2092228cf371bda339c9758e98875b11441d64487806a00f467044859a725024241ce710242388a128c9c313d609444ed42a387da56fa137c11f04dd0a66255829882e305c4151447d879a3dea1fdc62907f5016e02d910480ab0f5c02a419f8cd6067a22cc3bf16b10606254845881971694065414787fe051a068c18101a111de33585c288cf0f349304463810a4d6221bd4d5172d0b2e1fc843685470b2c151443184a2465a207c3cd24950fee31195e88047417c01143f7879214821e0c0850f5d0ee62658512869b3f5c1a685fa870b01ec76d43679e06375c20e8ec2864f4d6c27142f580b20f3c7e642f185d237a476981411d290ba60cc8dc7028636f216dc6af05ea0c9a16bc05900f20f3c11b42c3807200f46354263881209849448236848b09146d78049194909166988daf007a399470d81a31cc508de8c391f1058503ae4f58a070dbe282a03cc66b283900c6018807905b500c601882290b4e2f5c201913101d608da0ffc427078e4c1a03cc5a717ae00c4114807901d7100c2ca840b067a12a430292bb03fd01e603c80eb04c609146514263848a00c4114840301d6098c8858523144e392213ad0611d1d09160188403226208de20485950c0a1544adf41f5884e0b5c20741cd8092579209ec345048901367d68507025202e2018c03105b600c40268b790c0a10242ca85511fee4aec8ec83cd004e461c876867908a215ec0659006809b18142ca92df0076165401880791f5202d409e820d041e3c3466c8dd9009a3a1417b8209004e4762026c0490346013209ec605043e274203ac047076901369e38f0e806300c402680eb00f2328a018c0310b4e2f5c075803700ea01345bb8d19039a2b746af81e5256e1be47be82f11afe4bac9998d41027a01ea0e6c3bf276e35b203ac031009a2b749db80eb0b2a181403a803701ae3bda03ac3ff077e40da026c03108121654302855128063fdc1c2403180f200c403a804d039a2d3c20485a717ae165480286050aa208ac7fb8237076e09841d892af058632440238679014a537438781f50e064dd466d4237ab82338c01d8faf038e336a0e6c075009a00c42d38bd7046e0ba413a81cd200a57041158efb23fe3dd20e6c409076e4a2430381cc85d3401411583f6846f0134018823700ea013401883bf2ad2376c174912e84eb10443d88f7d22663dd211bd5c11bcd01360268075006201e41b38237081209d424690050aa208aca0186bd23b20f3402383c121d909d6802822b04ea4dd43808f7d05d2029213ad3c719b908de2048c890aa24dd4a0187010d7a1ea41e693c721da324c221924e839b08dc802404d80ea00ec01884090b4e2f5c2ca804d09b6123480286052b82154411592bb28061af41dc8fa904ea0fec7ba87131efa1f7c3d884e725da56d40e68ec087f70fec6ea427580764dd4107870104ea40a21fdc03b0b4e2f5c1df92ed20521ecc10787031b8a55fc0e68dba8773123491b92190e0209d61db87a904ea43b2026c07500620d9c80295c1045601341df83b907ef3dd45b98a42809b0fec7ba870f0e0601321dcd3c707ee0ee46ee43fba78e37a21fbcddd2b920ba602391d880eb00c403c807518f200dc68e8049200a1814ae0822b1ae202941df870f0e221e4437e83912baa4ad2126c3fb049a12c423142758886138a03ac0310812169c5eb859506ce0fdc03a86052b82154413a8ff70aa22d54513852323b20f348b682e90af501d602480752b824014302822b04ea02941df87110dfa4f1cae48d6480eb570403a860504e901d61df834500ea2da45b3824487ef01e4018840918d240142a8822b28061af49e391d9079a31ec02390ed091a0f0605284432b390d9e7d4803083d7476402d81ea84eb345c13a93c71ae509d602484090b2a123480d85510456500c05286bd0e263df43ef87b109c6103c22183b721d908de2a8881d04864abc0f5d18703de19e4a6e403181d600c40c5d3871a5d01d691a92b6806301e40758d2f006233b478291172ad23c7a018c07901d634bc03a8031014208dc66b8dd7182e062c74183c103d6562a11bc3671f5d00c603c80eb1a5e01d41fb85a717ae10c423b80eb0b4e2f5c2ca860708ce11f4ac581210926)))) (q (q (ReplayFast.packedGroup 6 0x10241308a17076203b42ae848886ef32040f282110052361424684150f721ec43af8255045602d4692886710ca07e456783771b450e4e7358caf071300d49b243778b0e406a1a1c47124ce0f8c9d8430fa7620f8c02183cb2b260e6a009c1e5006e0c3c00943339efa07e48678dfa83f3162443386c8802707e48fc801310010c6e0418dfd228a4dd2182c45706650b1658e85d10cea49c458c82c51fa22baa157c3cd0aa253742bd81dd0a461162153c21314a107be1fe80ab03dd07ee21a83c90aa2102450882612512117ca6e81fb054e41bc21082a2855b1d740ee82330426316c291857f0a8a2ebc40588110e061c5c41d41cf8f72073c3d841158aa210242d08114854b144c4fe4257842214bca75425384662eba0fac05908ba11c41d9855f18ad07be7ef95e72761073e365875f101e2a72027c2130b1208cc62d875d1f3620b441a91e926f6177c0e79337009e0d0c8864191a3d2063e38b83c0831300f4109944b263503ae02b825703ea064488d80311fea094c07586c1016a282a075c02900ae095c0fa819104a600c407584c7276a0ab2075c02900ae095c0fa819103de14f488d80311fea1a7412985a717ae0ab48c483d3251a11bc2bd818f003e19a42a782a5016a062407541f58062095c7fa805704a64edc0148b210d8214f434e8031055e571c8b892c51e920edc0fa42af93fa446c05a42ad9b064e1c7854191855a17147d6850703220ee2156c045073a11b47b8425780ae166c8684253a22e015a0f7d3b70a25063e0c781ef04ee36520f7c03b0909063e2418d3880af066c1f0818f033607bc02b814f0a26100c1148e4106c62c042cd85cd06360c14958916a8337015c73292e1033509168a7900683e700f4a0441efa5c2015c0a7851303de39947278227158e475420a87b5195236cc1df94e483df015c732819b80ae34d402b818f1c9e00f49b89408831f053c7188057a5c2015a0b7c4430a8a0eca02bc057029e144c01882450d82095c5904057829e00c4316819b0496094c0f7836300ae1b040b785130832063c0f982af05760ddc5814057833607bc1b182530496053c02b82ac85b705246db42ad806227f458080b9055a0ef480b8a95028605246e041ef85b61b040a782530336092c01881ef00af015c289435f882a0cc63dc87b1101e1ea42f141ef880607ba16dc14f006238d2129d2e104a509b61ff803d25aa49f4106811b0b92508c9c542538336092c0a7851303a506e60188e4483374b840cd418f87fe106435c813b04520fbc0c783890b91066e0cd814f0062144c0dc41ef964208a4559416f96420e4c36b911128ca1b447fa835f06ae2bd433d8b1f02de2a520dcc25303de1b0459083930dae4444a3286d11fea0cc41ab8af50cf62c7c54a816f00f60f3458283bf0372353c6e28cc3077a06620b7c14302de40740148a350efa11ac23a87c9162a1fec58841ef9c8a09b416d91d503de32b216dc4150f623df44c0897f1b2a348ca0393fd0292029c1128d4b0b0e4fba136cbdd1ab23bb46068dd123aa04f466842538c5a394c3608b210cce1b5c88886d1272e0d5c30e8627152a0bc4a53802b07f507be97687b11efa4f146db419ba5c2053c018851303361b0459086d728ca1b4404481d3037318741548225053a0b6a0cdc14f0a26022401881b90336074e05b89fc83370224018822513fa066c05941b99dae37b479984150292048c5e1419b83ee38d40b1927d0e021c1c7be87431b6e05240538175045646820a7c14f1cca07bc12981b903a61b04018819a84a706e40e986c1029e00c41298d1b041e087c56982578dae4e5c989425384a6074c0dc814f03be2dec12b8b79095e350a12bc14b29e61f8c38b91e883bf08cc36080a1041e4dd49ee81d50e121c040f181df0ebe203c7be825716c617848f4835d0cc214642a4814d2219094e0dc81d3029e35bc6f2823326ea30b42d38bd70e023df48ac84af1d21074e0a781ef1c7906e6122814f83a6053c1298de9007e00a46f9929b0372324a129c26d006207bc0a781d304a6448420a87b11efa433c654426d83de053c0e98efd1bba00a420a8f070f6a4a6c1e68cdd077e53941108ab884a73cdc78d8e09005210547a787b525361bf468483bf256d093e97f90ce83a709b4360814f03de00c4252819b8806524411481d315662c84569819b049e2c0a0e9c403292208a409a8ab316422b4c56f819b06562c0c0e98253155912960f78da903de053c13684ab094a52440558c9e895710543d887a929e6418474044a5807e06e61df81b927f109b60a781ef006209b4233c0311b6d09b67299491015609b4656414fa5c2053a1c9cb2128ca2c02183c139032f1444233414f83de0c1c0a781971a6a035e01f80d6832f00fc2d38bd718423c4c6b294c5041a502409084ab1d11053e0f78307029e065c9c38d0e832f00fc68a8ddb1746169c5eb9409024212bc6dd414f860e00fc0f785a717ae129436081970466035c01484150f661ee43d890590f221d7c4078f7d0f522d8c85391e91f364564330851907be053c0a6805109c615243fb87f90f9a0e4c6a28b7f095d0e4e01487fb089652dc1c986170d3a148c3bb85c9041a4dea0cbc307007e07bc25286c1006234ac0c3c16b2812531408d820d0bee2c845058187033602d40cb8a991606018451d814f029a) (ReplayFast.packedGroup 6 0x4fcc0aa81890d3a52349fa83e3252a392c109823905390c4609f82f70666029a027c21300b206243528c51189a3ca496a87090e021d7c4078f7d009e47647ad41799cce34c4188850f04260cec09c81890d3a13ac1f48e4b1cae0c9c0bc92d4867709840c486a51cc50c467338311067639946988e631c96395c70d81890426144409c837b06ca0a7219dc311025634c47318e4b04260c9c25385a106750d9602985a921790cee6988e570426075417b833384562862188c2611cce1a940c4cd311c9614bc0c442619cd60c448f38260831f0df40c743298b125642193ce691cae36bc1438e4a86230b5c8908310863b00a46c1409180760242188ce47077234ea187cdfd1d5e3d6ca8c8f5c811f316404742b59e22377c15a8efe861700a471d4301893250ca16dcddb056a336a16bc0131c8d07361df81cd1a290ad60a495d68007048c9eb940904ee16b400142b38052357a156d0fd00b20f2c18742a78cd20eca14ec9d525a9098e93c8f1683933a3ca218f24805b1d7c4078f7d009d004e01680131ca906461319042812f12640a58190805b00b47078e6b005a07240148097053a10046858f55290a04547b4429d9cd600b40e48d0b1b420efc024912e852300e43b041c9805a383c7358029005a025c73c81c91dea3d540be92791ed1098e9619372839300a484b8da11eaa4dd43808f7d07a249e47b480f304664f748f4915903ba04fc0e48ebe81a3321c0a18c84805b025c0168e6b01a200a42008263022a2ecc12b8d0c84c72ecc67940d1805a01049bc8096805b39ac1858d251cf239ac01680d1061632046ad825180925782068ce6b005a00a473c830b1ab63614692817d063900b60168e6b01a232641538d2481a300b40688e6a830b00a468c40d19a4a00a4afb8df924f23842016ce6b1cf2025c01680b5030a04e428882111c4a27440a589bd04a20d6418880d106020c643ad89e11356279c504822f14190946a5481a502d24b6cb058250830b4dcc0128bb3005233cc12b91d91a1900b61598211005202141bd82b5005a274453e818504c500b609c82b501e61444108802905220d641b5837106020c643ad84d3045608cc213843308763f9c01683b7279a31248398fd32a160f8c16b8e6085230844014808506f6098e131869d1c4a12649248e6124f239fa131c51102723fec81882b501e600a42698427087600b414e83b706524f3414882f305f24e947fc82631b0a153ca5f426380520ab473082631cfd0ad60a58e24856703cc28893f3025a129c0aa8c6726e650fc1db93cd0675017e15a82b300be0d920bec17d08290a9671992371a6d0a8e0148e5c812f39f400982a5012e3cd20a2cde3280e09d204bce791cd60a940098097064e0a8c1bb84150f621ea47be87b90ebe12341f782db02890a8e20a87b1091a0ddc93c814506660844151414588c63b5ca038144864f39e42468e6b054a004c04b84150f721d7c19383c307c20fbe645821103ca095411590391bda0a8e10e82a287c300a46f143c380521234055886710ca50cc1cdcde3066749e46f643279cd600a415280131e4e39e420a87b1091a118c3d48f7d00263cec16dc48d0b42406c2a88409045617e405286bd008e0c9a152ce6b054a0b6c1994393808e2072199cbb31a090a9616d833301720a92199ce6b012e10543d987912042084429791f50b7212e409a821d149d0b6e7358e79012e0ccc1bb9279082a1ecc8108211236e0874830816114fa0b6c71a437780f600a410e906102c20ddc6df8211028629f21bbc149042229f2199c2e1012d07e638780a6812f39ac04b801303f20c5a18dc0291ad90c5e0148e4883f339ac04b830b0735063e0c78834812f0c6c18b809703f210543d99021236e0c7693c8da286370c5c18581f8854723bc4769432812f07e473c8013080a0c5c05a830b0546025c5138c78862f07e400993871af10a8e432837b27fa161c24694331b46154415190ac861700f49b241f983f2004c73c830b24f20c5c68d8d872b5e363218bc37b04224b543848701100a0c5c8db8f5a862f123418d84631cd10c2e6b78f29091a4dd43808de508c649e47954305862e118a0fcc0131cf202d46c78f2d090e4c6c380830519fa123404181f91efa0dec6ff8f75159e08ac2c3901b1ec50c167be808319ea37ec1998f752ba63d6a162c059060907d601a847a802739f41859013063a004c1fe830b008a4ec485983cb073e01841c581f5160a0f0c3d18829058a11d42b895de8617004c8dc830b063b004c7358e7900523964ab38427085a5682001c00300124ff218bc82d09be47a2185c0131cd639e41bb80b91f6e046c1e39307084e56847d68fb706460c7418b830b141227844f589e70c7e1d9a1bbc491002739ac1dc8013068700a469740138726004c05b90fd016e010c1a181d2861f0c3caf3837687734e1c735437788c20ddc859439d8052404c6be43939cd6004c1c99387073700a46c24393a70e084402184150f721d7c17a81dd04aa49e46d182331a490dde1f183ae84c300a473040139cd639e400982611ab6320420a87b11efa4f1469242619cd600a4130838919e50986735801304260e2466993d726ca341401991c2802739ac73c8393190208440148d85172a2e4c1e383771b2e470c8578439087e144400e80211a9a148c24c80131b46)) (q (ReplayFast.packedGroup 6 0x75e02d8d77031b00a47d48d6c82070b9c8eb405b9942188401a8be3006a0634112860b00b6300420a87b30e06419c0eb831480b7182c112802906e636ac024928b2b1610543d887b51efa1bf47ba80a3045604fc13e81dd03860364a82810327663a3c5f2802b00b5075e08d8278836708ac081418d93ea39420bad28b247103de02b8d7881e7050c043837b084e10ac2149565088644f45e0858f0b221f743f1878520b21cb43a2877d10625054349817481b7417c10f859b02060bdc104802b035206ac1248bcd05760aa41a98a37294e0f9c35a94130b9d02ae0119013000f075c011825f000e02ac1598d60815702ac00380da8157001c055404f80523c12003c1d7000e0c2c71e8007a70e001c0eb8e56800f36bc011911b000e013c02993750e023df43cc8f8323e608ac09f860d009e080c01183d701e6143c9e682992236010c20583952b86432c28093ab0d9a113c23b80f708d242a433c8a54819f00a406740db8046075c1eb911b04be036a067cd7f1afa34646c0829d1b05001e003802303ae446c12f80cf0566008c12f911b03ae001c06783d701b700a46c0821101b5033e9c381e8800f008c88d804f0c1a008c12f8d311c7a008c88d81d707ae097c18c80071e823cf40c68f42800f1684011911b04be0c646d793750e021e647be87090e961d7c01d80830ba60e2c030837d00a63e0c8f981b3045608bc116813f0126398ca0b8e6703c61dc41e2858b0b1a0e941d384d9019e151c3f887f9000e111473241e38f3a1fbc3d2879f06fa1e642e980232236505c73387710b1616342a383ab0cc6033c7ea800703c6111412d83611ebd077e0148d7c83af008c021804f01ba0bd20abc407069503762b2856d207e0f8c85940db8052361406e8d808157008c0278d3107aa02ac7b8856d2169008e0ef91210046036c6ae81d71df1008e01180ab0082447c01180db253607bc7218c431c75008e06d81df03de03cc1ec815707fe1ae409c851109aa4f341f6802282af0f64723803106f609846b180291abe479c6b28d15010a35a41af93fd27f6052c0ab8d3c84c300c401e830b07b2502471f812102ae38520efc1ef01b600a402781df1c7507be06d8e3c82f34a0c89c40db81b60f640bc81ef009e03cc28893cd04060c1c06d83d902f207bc0798511279a40bc206802282f305e41308e4b02f349e418780290062397406d851102720c3c01490971a5e083c0bc430f81b6425c018830f063308441078d8a861f00c473385110272425c0bc8d3085c300a46d640db85c2036a186c0291e3d0bb60148f20853b105424684630f61098693c831681b7098406d829d00620bb468783d11a7634e420a82330662479c69a42ed84c20d0c06d429d809e183413080db24f20d0a016c213005a0232130d38701b508e69ba8f7f23d107be306804e83bf49e430640db85c2392c06d8d3083ab0d448ac40db841e36bc73583d901b600c40ea91e703be055e80683470206055c1f6938126a5077e96a870100620c3c0ef8e6483ab00c419340db809e183493c8405007a083c06d8f591bf63cf498d852f0dda07542d08701136e0edc1158f7d084e47cc079813f01263aa40a58f570816143c19e83dd09ea120206dce6b1cce083c352852f242500b6384802d0e01013e06d911b009d036e02780db04c2479c0a740db81b60c2c71e80db809e446c06d418b8d5e17320c3c0291cbd036e027912101b600a40c540db81b6448402740e18b36087c8ba40db9a62013c018820f064d013e07080db009e08e40f78d670076098478881871bbd038613080e1009e08e406d81ef0796479c93c93871a420ccc6cc423981c2036c15140e19cce036e027825f009e404c02782390796098407080db0086479c17a89f51ac6359435284150f664164a5b842720664ec41f1855f26a508e607080db056627d4070c0db1c79037601484c51af9036e11c804f07aa03cc070826107160184108829d2bbe077426280dd082a1ee43af8255046649e406d429d84c208e402783d501c213141ce4239942a03820c6c6a500764dd481d87090e0e0f7c40287d70976063487a40e184220984027816b01e60f548098239145e2ae473183d500c21a94586832306320c345358aff15e20d740708d310e3e04843bc82ec8473013c11c90131cc508e61308211009e1a94079838b02d601841e287a50e521e743bc806101c2288451c832306320c3450d8a2d14520d74698812105d9013e170804f04720a7477f8ddf00523c246b3803d04c2061e8f38f1924f23c743608186853b08e471c837b009e098411c829d1a2a021429783d90052357c8f392791aca35a42c48415286653ac9fe8331093208346b1822b269e34f214ed4c9009d08e611c804f04c200a414e8d211b02479c1e78d9924f20cce1b58d9e847308e414e804f04c2345c0148d6d23ce0f3c6b9841524f235dc188c23306610a769c3804e847308e40278261053a49e4188833304220d921b5c23306bd0d9620a87b320421e449c9433b84ae366a188c21106210cce12b8d94862314bc9e5429d84720d0c02742398426531c027ce3d05c2013a0c4c4a70622410a0bcc52f0539013e6d78e6702f2098469891e7010a084c0278511027208e40c48e651c96386c1bd92d5053a126492f870084730f3c0798511279a04e402c84a718ce) (q (ReplayFast.packedGroup 6 0x19469580352812048470a406585fa0ccc03280350f1a009c2d094c5041a4c82199c333091a10242d0878d079228442a88025003a011c9448443067a0c946d4433d8c421c04833904d0236083489c928721d50cce68a84150f62012424684090b4228442a8832788860c967be87a9014a0c8e271822b28a10bf605a80db0c4206d417e806513ea3c6217ec48d05fa0c1e01a841528121ecc3d8811b0e063df4826820d269a08ac7ba89f51bbd0bf668a8d691ace0214a19860d10cd019631081b51ac90026032800900b505d67be817480b700a4651400980ca002402d424d8e061cb4a23923683c712cca7140098c4200241738cac80130024869822307e2141c08d81e283ff011c98c41e383c6188420383fd078e436c7b89307251214741a5910883c7507c20a87b320b207fc25e4175829205d413040098c4200240f14237878e0932004c00901a300ec5f18c9c801306d40049117195232740018caa817706640684009a22e08dca0f80bb001232a211bc4b3222e05e60958373042e0bdc11b83250ca605e2004c083082a0be43d880092a324a9c65f42f9882a1ecc381957f193505e635d85a502f109362cd82f7068e08241f681ab0499078e6348621222e31f42c481e318f60be46369407036a31ba17ccc69222e31f42c481e318f6174c20a87b11efa4c640f480472315078e04293fd082a00443d895e11efa31bc89180a518da08ac0f142bba22e32aa039c40700e50a962cd951082eb4fec053406580b601940ba41ef8a7e42a4af6907305fa2862032c2bb0c4201940f790d304460fc4283811b054a0be420a87b320b240841e38f71260e148c21395272872370a17cc04507fa2e841e39307084e568412f8dcc854b571c6da41ef80ca0aec31090d307e20f24983842707fa01140f782230a0e046cad08049054a55d420a8bf10f62439c1f542a58446141c08d95a121a638c20f7c40706964a24875416d878e56ea032c2bb02da0a943108c2500ca344c20a8621042e34943d9905916aa0f24a9481ef1a22347c17b9319003a009c4df820880cb0c1c02484150f623df4052822b014604fc3d990212bc255d42e9821700ca35340f48d9c80cb0f2403282f9061f19a486d4307882a085c5b280490f661ec48108f7d014a08ac6ad82f98792549c0328523263242fc00e89bf086d0a960b682bb054a0be488b8d2085f301242e991171aae501c20a95e11a921ec46cc82f59efa462c0f442a582da445c94582a4846f04aca14416d846e0aec31089f5079206d40b68d1f042e105469281ef8f72203c3d9902120b2162484e9527214e109c291822b217d05b631081b500ca012420a87b11efa028c052813f045607bc1874065806e01241e48337082a08343d987b90f621ed482c90210f5a3df43d486fd2a4e05b405180a50a46019411580d905ea2e1c8b090bf2212169421b42f5891a1b041d084e2846f0aec3109117036a08dc6908d990092105410b87b11efa4bac0528d49045604ac9a64237806a445c20a94090f661ec409087031efa41341068e21006a502408d8ad11b6906d61e484072632114c287928900ba06d40ae92a9046d0b1e88b8d808577188415d82c705ea01ec20a87b320b200a417c8d1907e20f946df42f985ea01ec20a87b11efa00a42c480492aea098405180a5027e08ac17c807b005212cc11183f1088e0faa17ccd411afe12b421142f58052434c69742c7857600a410a83371cc10aee88b82a284ef368c3528276854b00d4152429780520aea0bac05b052e0c1c0ba8d3913ea445c73d41b5880e143c98c84532156007481a95f282eb05d41918327006a00c4014804905ea06d47a681a327e23a8a0dac0490c4200a4018803505ea0b1c82687011efa028c09f8f75045606d2163c3d3188a083412085a10b4642341b693f1086e06a417982f91d460b1c0d18f4c864f309419140f581ea520a191c2970633188401482e71a5d0c3e6ce92eb1a990c1e02d8db700520bd46d64175852e0c1c71a81751a710c1e14b82f500f605d41a142f58c420b9e20483c7251218242a884211fee07aa171c0291f5236b214bd0d3052e188417395751c6a55d4171807a85cf36dc0148dad0c420b8a073c3c7260e3dc41fe90db01ce5662171c409008a0f243048551251207acae18ff6857700c472e4297a0ee00a470c8fa91c45097e4df840723ed043e10c836d052e043c1c140f9a78e097a02dcca100b603e49698223026a008492b83e91b560124102822b05534bfc05240f981f238a20ebc58909261054a1987b30f620e041bf9059217212fc7e286a7057503e602d906104460aa407c8dab010a01247288e170806471424991990c16075a15dc6a323490aa615495751c2d0aa620a87b320b236f4a948dee853304fc0f4c40703d109f620b90d7076e0e4a130c48d2ba1097e204822f079a4a22117c6090aa210248ec81eb004a090c1a68ff70bf60fd498841d7802e0b8a081c13521e5016e02d8c7303ae174c68b8029009235b420a87b30f6241647be80a3027e08bc20381031aa2565469f81e9a326475a081c0291ada01247be822f014a08ac0f481031ae907a60248f7d045e029411581e907b652b42598d790d4a209425f422f8092029411580a3027e35cc8c292eb1aa234fc0f7c42307ea024a0f4d44f1a7e078e09582172699) (ReplayFast.packedGroup 6 0x4afc01c83bf0722148c1f983bf0052006c72e841724420a64710401b9812301c00d41e183c22ecc24f8e7517aa2f6409e41e19766127c01482bb1cb9059e0428039077e0dec0b38412818f030400480c71766380c0d7c289144d031e00480c1058e2ecc06341178806045c0a982e50719031e024808500720efc1bd940f0826289c148806f0f62148c0f381e1035e3df4374841b018e0fcc62f823b1dd50b1e5d9849f1cdd030600483bf1f5e00a40608fa91a5d0b060cd8e36820b066c6d140c180120efc7d78d3900120efc0608faf0685006e024808500720efc1bd841327f20a4403787b30f62079c0f081af1efa006c7fe80a5018e3e1a060c009077e3ebc0158009077e34cc06080b3020a0b1c6904105801200ac69980c101660efc0828009005634cc06080b3077e0b04163c3cd0c1627ba160c3bf1aae105c91082991a9103061c582c1018208d6690860b03363492060c16b0092021401c83bf06f6104c9fc940f052201bc9f687b30f6210a416a8f7d035e3ff4052801b0682032411a80e30e3e3f54060834517090b0668782bb80720efca07806f04e7109c06c883e8303012437d870f256a53d40524167a7f2503c3d99431139e4084aa14105879a09ca015cbb3001300ac64f802b1c7204148dc8008820b00ac004810502ce00c401489d71e11059e4eb8029184a357a082c0090056041468a8de102ce4edc6ef41678052059c6eb4105820a00240158181276e390a0c0cc25005218846af80651ac90416004802b00520414ac78dd6820b00ac0048029020a06049db8f08820b00a408280290c422b643808f7d1eea08ac0c08c19058d06063108180820b563c6af40098056002471f402b820a00ac65041058056041402d425f805233c2082c02b00121884082804523860b9c869825f2b8e340212fcd03078e3dc42918ccb19222d3c20a94eb0f6208341f88f7d19760fac0a094e8820b00ac15d802b13ea31aa015c02b0012041418b8201a3720a9a082c02b00121884082418d8c16015a082c18d1c9a36ac84f804904be04141d18e28820b04c4253914f0802101c229850b27a20804823851f0209097e84f847d05e255ca0c6c045238636c48698049008a0ff40c695e123862f4412f8e6c831b01148e18e2e8057063401582c11f524a2c018802924a63c8a160c18d0056188417380290062309472e418d80560c640c640cd8c160332077c50b208e03ba11bd1d70596059207bc50b26bd00ae31080090056393407b860b0052049c0cd8e54824f46cc72440f7824e03da0d3c30f081d049e6128e5081ef35c468b8d77024e00a46b681a701ee35d20d3cd51005235b402485892bc235cc1e6850b08a6099c86d930b027e151435e80a3238e1772093c1271a2d03de30591b301ed049e0148d6d16de103c6b98b6f06e6085c09382371a7d03560148d8080570024310802b034e0a9c06a82c10052445c6fa42c181aa0b04014834c8583061406ac0d5058200d402484a10a16416c08d906722f61c0409f8f7d28f63dd411582c788720fe48da801fa64a0f4c00f42c180520b1a06ac0d5058200a462383f915b21c047be8f7504564c941e98439236a007e29f8397003e00848bf90810d2249b2160c5890942142c1e9905b263a046c403870b20cd03560148d830b1200a45bb804907f24c941e984390a4614fc8da8397003e00848bf80d524d90a9e0148e58834f00ac00482c1034e563c88b8e02834f0024015958f05820a9c19e81a6869351d420941a7a22e3bac0d39395027e05040f48eb4859700949b942c1984a0a9eac78d328303101c1e4928907920fe420382cb06960e5c4d8801f030242a2089d1b31a4100ae004802b02260a9c01482c106920d361a68df6869300a41a48f4f069b0854a978aa8869301241a4862108f10b060898029276e3972153c113030a094602480291afe578403d90af1a8208de97f92ea8227077c0149117184a3d1a015c0090c4200ac612811282cf10fc2918589042a4852069d04326e608fc06941138c42044c68780651a69035634e86910b62420487387fc80cb0f1c21c91c3084a007400f843f07f2059c06a92ff00c9059e69c843f07f210e48e1801d078e144408885230b120fdc267869d0ffe16c2089cc250b4e34746ca8d91009257846aa8d97095205e46a241118cd60a9a06ac4a702664f8c0899233069e059c16080d5265a14741d9402b8056445c20a87b11efa388473a92eb1b6900ae10b834d006a00ac088823720864dcc9a7835301a7034c0b342379c063d941288eea822342bc0bc402b85ee085c2cd9505041200ac01081ab220608dca04811b05920444160912a846f0bdc2cd8209004e08dc1a383ed00f10d3688b8d9326e6007c8e1406583323ff2004c00900ca327a19ec62103690566094815880cb0024032830a86671b0472343078b420cca039d1dd051d019603280091c71018e4f689a900c62702032c00900ca01cc0ca42fda80e3a32039c009092201960328073060e00d417e803517c60124204862117f228442a8842108860ccc9e38ec88667123419292ce860f34546a780492bc24f1c6b2407380ca01cc695803505eb4a2c18a407385ea0c1c17a803500ca01cc17ecbe31b8901ce17a82fd00e6390217ec06503ea389a17ac0651a2a353c02484152bc21ec417a8d6480cb))))) (q (q (q (ReplayFast.packedGroup 6 0x321c666848d028608bc8ec8cb10176011c8bd40d1806203446378c7918fe061463d40d1871603ec1c593df0c16066c669407580f200ac00d80090c4203449e380f501ee1af4285845306f604dc63e8c7f18d2162420a84070f721ec440792a100ea177209bcfaf076e08da07ac50b0942051c1ff86b902ca133c16183b72949034603c802b0036002431080f501a204dc63c8d01278e57dc6814137876e1f9401394cf076e1f94023813703d204fc0a7930118d1053e0f181f2826f04dc6378c6921ae31b209bc37b007a0c543808be319a2384ca278cce81a303d41db8407251208940688c79007a182ca04811b04f232c2068c03101ea0edc3f28047026e034463485b303d104de09b8c6f18da501c6344137807a0bd207acca701070b0c6359219193901e603c801b00b501e6015801b00121884041906125a60074111813524ae0f8c07a83b7075e0ec403c80af06e61f942aa813706560a042b2827a826f4e94076819c81eb127ca1f8caa810700ac00d8009010604dc63540838056006c004862101060edc07a838b0c16053c65740f5aa0a101c94484530a1e03d4a55414787fe4f442cb840701ee453c0a38667070d06be6368c7f18f631f40438300831b182c02b8d0480eb151403a418598d206060ba92ce82cf321464a9435192d050e6438ccf19a20214a19413d828255dc3f24117969e045c6764137a87632aa098c38b076e069c7de4113a78e328a07ccc7d06f600a4a198c7501f231fa060c029018103ee305819b1a090306a658c7481073ebc635406f808e0c9a015cc9f0037006c004838b0182020c0158bb3026100ae004801b0182020c015806f176604dc2008039077e377c78c84112bae1ecc0a587911d164e8c1c7406f8012006c0608039077e03ec81486ed077e104c03787b48107006c00480c10056020c08980090036030404183bf01f6289c528813d069236a209ec9cf1b89044e23e811282633b2c15a8f18822700a45d98f0881f72ecc6b340c18056030400483bf0072503c2138a270a460a6a060c01b018200ac004838b1c8e066c69583bf08261ecc3818a270a4600e4a07842724fa40a408d820d0b7653f2060c0290056006c00480c101f611f471d40fb80720efca52927481830304015801b001246cc01483bf1abe01ec1a48dd6818300ac28684a107fe00a400d8009077e46cc6af880d259900ae07d801b001200ac0608bb31e29030606092ed0f623df47208da9278a389a060c30b1b52390c0b393c71c8900ae00d8e3f00360024060802b01f6006c05c830b080e00c422982210b36447c12e93b3041200741799381076903ee00d8e3f0106006c00480c19b5239045dc8bb5027902869e38e3a8107006c0148e3b00120aec00d8da88057006c004802b0142020c6b281cd1a9d020e00d802b014200240418ec705b63c4a050c01b005600a400480a11ac6353c6af80c11ace34540b393c71ad1030600d8009077e00a46af80311a2a105c91082991a7902860418ec7077e0d246ed4083877e020c91d8bf481070efc91d92ed17ee37143d887b500920dd498a402b803634ac00d800900720efc0158a5125da1ecc3c880c1072100ae00d800900564bb40a1808300720efc1bd8a5125da1ecc3da87030f2249f41c884b70eea16ac037d4e51bbd00ae00483bf0052020c00d802b02d600e41bd803101422944a0792ed27f25024106842b08521ecc3d8811b024212e425b85f71efa1dd405a80fb079a375c60b806e81f7145c4f989f10cbe1a1430c878324de278c0de830913b903064e78dda8057006c695801b001200ac60f8c1d02d60efc20987b11efa376c037c06f2a1a0a42015c0090052006c97687b30e06562c71d94cb1c29006e00d8009005603042009513144d03561c5818d1b71030600480c7018200ac00d8009077e012406a80fb2bca0e2c30580571cf103ee8b3823a81ab030400480d500920efcaf28bb31ce9035601582190012006c01580d5176638ca06ac401026e495a060c0c1003600ac84f847d05c10306004801b0056030484f850b08fa01ec113840100720efc06a813126ee05ec04e8021084e2c8c994826504d21e440c040d58052576470c40c18012006c0158bb30052427c23e8e5c805700241df8faf00560024060838b176608d2060c02b0012030402483bf17660354305838b033601241df8d9d2bca356a06acd992bca355a060c02b001203041c5860b033634ea060c0290056006c00483bf018203545ba8b710415035600d8009077e14441e68a2713da2c144e7827081830efc2e98bb301aa366428883cd1b421b042548b072bae352488894b0805700241df8faf0056006c060811303090306015801b0012188407d91b3018103be1ff840709420f3407793d102c903065c480c08287514c3d940fb81aa182c1ff803903f9030607b850b04ce475c22983cd06ae04fc8c392f90cf2206a00dc0c105c6006a060c01b00620024310802b054615442048609079a0abc94483ad0cee51cc0f5401b8182002400d80fa81e7047c0a191a701e503ee0d780c7877e50fc6da401b818e030400481e1003603ec71a8049077e579473b40fb801200e41df828b01f508ee1c5860b00ae38da07dc16700920efc07d8167180e302409e8eee822f101c08b41e7a3ae01ea00dc0090182031c0f08bb3077e) (ReplayFast.packedGroup 6 0x3e142d0904f278e43ba035c01b00020024108803703ca4db49b28d168037006c035825f005201ac00d800119be4814035801b000231d49c3800880d7006c151801b01a20004004824f005236b400dc07300f2571c00d806a80f3006c0008009270e31aa039c01b195501ae0008ca080bb433420a401b803601ac02283fd07920e5c7b8853700ba2f5c03984090b4228447c28383033e1a6410e820880e70004004824b00e63eb42838135017101ce1068db5187239ea035c08300bb006cae3805d20c200040048031082a1ec47be8451219e01ca02ec0010012092c018805c80370004004807d00364e1c69b401b97ae01e4018804900d6006c23f8d76803700c412580f7012e107c970828d0ad6156c1d9844301463cdc00d8e98814708cc7d54097806a00c4125804901b6025c79b8f3303463a6204bc03500923e6c3878703143a022a035c031049601aa03ecbd700fa36d2041c0011ca101f6039807987924a3429e93b5003a00848b0811101964422039c0011b5501ae07b91d680a32f8c6e3401b89320c7a000c05100e6000400d806b082a1ec47be83b7081216848ec85511f0a011c03a80a4803701ac03980010052006c65184090b4247642a88027008e497403ac22b26d501ce00080290036044a000c01b000232b2035c01b1905014600d805a80573564af08d9a8037006c035802a809710041c1402b976600ac6da40018002095c02540338fca436c02385451f36471c12940018002014409d8401009616241bd8033010a10543d990210f221dd4245852f23ea41e4a5d40338066320a028c00120c2012c03c803306f601440428073076e01d46658cbb00fa0c0467f407d805204f46764075806601cc1db8051010a012c2c4802906f64ff4a1a8415196e32f4a1987b90f621f9420390db08a6122c4078f7d008e151405191ad0bb901cea1f804a80a300cc2e9802b06f6059c648404b805632ac019c01b005652140634001816600040148033009631d46348c6f00a201cc97f91e880e704fc0a4826718f50146059804b005600cc6348c7d000200a463a8c79082a0a743dc87b118f6203c7be840704a63e6c2a2804721fe020a025c033007a4d9401580b3195500ce01480b300ea328a000c02b00f2092c05a804b00660004028825718f901460289043027e08e2028c03d005601ca000c02b00f2092c05a804b00660dec03e8b2718fa2ca45928c6d18d20004098809718f50006119808700520dec17f9431242e0004028849b093a4fe499a852b0a49012e0158079049602d4019804b01de31f463c8c6901820a7463d40ef805601e412580b5006601f601e9365005632aa039d3651929012e0158079049602d401980290096097c6768c75065232da025c0790056092c05a8033009608cc042837b058601cc63e8c7918da0b34249938f076e1dcca6c8c7a80e74d9401582f91a01012e6348c9519220ca4642403380520efca4280331bea0bec68c4033877e092c2e994448057012c0148ca300fa00acacb8033003a04ec35c8403083e4b84291855b27f20edc1d883b307da554a015c07d00e600ac125828f0042012c8308b23045603bc641938f193503be0258ca880e700ac125807300f9017602e91d681c70edc3f2805d84420172015c07d00960e2c015807901c60634077906101f103be025838b0c16015c66940e380fa00ac03c839f0096169c5eb80ef076e1f9400e80e301f6182c08b40fb832603e60258c83280e326a077c07d00f200ac02585a701c610443d987b10e5a3df4239804b190620bca2c40e38096327203ec04b0062038c03e8c7f19a203e40778d09192e4bd41468cc081df038c01880f90b4e2f5c07740f98062012c03e8c7f01c6334403a8d032526048c383874301f250dc68640f981c600c4025807d18fe334468192930e021cac7be813f192e20bc0a48cc103d2342203ec07501c6012c07d8c6f00fa03e463d40fb81ae01d203ed1b300f903e60be8c6881ef087c02e40e38062012c656807d0096169c5eb813901c62cac0cb40e380fa1ae407183b700fa04e403a824b0b4e2f5c018821f00ba04440cb40e3807a104c916902880fb012c635807500fa00f4125804b0062036c17c8cff192232ec11981d51a0901f603e83b7049600c410f87e500bb166c013805d041245cc9d9404b8096038a068c0290062397a025c01b009600a4a428dac8097006c068801b144e148c1df804b041a092c01880b308060a3c01081e5037a0f342cd80e10412173c1848a9e8167006ca4280b31a1d038e00d80d1806201ac6db404b8036289c1df803908261ecc3dc875f0f6a1bf43a3824b009602e410f94de809705ac025406b83ca0a42025c1e52b9201ac12d800f00960b4407181c126c21c82059c01b077e00e40e3407580f200ac00d800906f6188403a80d129f602cc6348fa918de31ec0a481af082a1ec47be80a7017708acaa640b3a9f602cc7d783b7193a03dc07c8409251208bc3048161017626f207cc3b708124a24649822f0c1232f40b08141137903de6548cad007a58046558589082a1ecc3dc8c9b0e06203c046820d195e429c07ac22b269d034603a80790056006c004837b0c42034407a8c6f18f231ec2468c69010a03e4636827d035d03d63108009003600ac03c807501a20dec01e80f529c2502207acb3b1996)) (q (ReplayFast.packedGroup 6 0xf2c7b8800b0a46549c16b402f8066002402d8f671dda38140a48c630002017c6ca8bdd00b20f2c0309253042a1c043838f7d0e864d5c8c280a703ee003c82080d9005e05dc29184310e91016e03285890066000402f800900b20f2c6c88d551a3a052420a95e10f6200447be9419014e3514115805b03ee410202dc4150f761d1400080d9005e05cc291811b29d608349a64033806627d402d40338066019600083cb00b207dc820802f0a460854a75405f879602b47b895e7260d016e00082ad015a34e2019c033000201641e582ad03ee02b4820802f082a148c3d990212a4e356a019c009082a1ecc3d890210b12000402c83cb055a07dc0569041005e148ca938d2504c23672017c0590796437200cc001049600bc00c800107960b7a00cc24b00020064017c0b705590066004824b0b4e00041e58f71260e148c213800b05ae144c00c8e051ece3bb40a4802f152900669e586a5082a08343d9850720b256f2005c00107964c1c7b8805901ba156c8208461297d00268f38001800200240058ca08013000400493870031006e115813f0125006600c800b00b50066019800b00be31e44eb80190066002c63d8c690002002400d8c7f00c710543dc87b1101e00da02fc0190066002c000800918d231ec246801b053a31fc20a87b10b4201762048a110aa201bc3c640379efa0c12019c0010012092c015c49103290066ac7800b003231a45938c79082a1ec47be802b078e1f940da8027008e31bc0529407045631b417b904e805700640058c7f18d2000400484150f623df40ff8f9a80334f1c00c83c900160004004801b005606d40198b2c80572d440da401987fa101c0ab862d07923dc4983928921d1002e039800b00d6006401589d7068500ae039800b005234bc00c800b00d61e3402383d308124a247c2855100be01cc00080090036169c01b805d00c62df454084210055018e50884430f1a011c2048551060d0176005806b07a600647c28409251200dc50884430aa201cc000800900362d4c68e8421091a105410881e50f721ec43af87a90646095201bc019001601ac3c680470812154402f80730002002400d8b831a3e1084108802b83ca01d49b44019801601ac02f807300020024014801b0b4e006406782511a31006600580730002002400d8019042207949b68d0e8033002c035802b00360004004807300be00646918b8b00c900ae00d8001001201cc02f800b0032169c0158037001601cc000800900360a74687402b80360004004807300be002c00c824b016a348c6ca80490422079420a802b0f721ec43da875f1efa1bf412d8ffd03860d6409f80d9033a046c13b4037950230e468e40199a3e30fc6cd400b80be0004014806300163c846f184150f623df4975827480170f34031805f0016154420491d91f0a007402380190002002400d821103ca4da4115946e80330004004801b1bde08440f284150f721d7c12a825b04560d8c0418dc68017018c02f800b00da006c00080090092578410881e526da4da45ee8c35082a08b43dc87b10f6a1d7c7be86fd04b63ff40e1814d0249002e02f806300da00040048ded03ca002c6f3801b000200241088ded082a53ac3dc85230ebe458412d8def08022eac5d383631b8e04ec52d400b8002006c00481e5006e08445d28ba9091a105419b94eb00ba1ecc3dc87b10f6a14b411887470ebe002c37e825b038641846de80870032513a036c01b000200246f48c3f1e6d018e02f806323720f4c7b893070a46109c03e8095005201b46f8409580925784248807a80fb00a4000800900363d1410893cb1ea1018e8dc800100120f2403e8551081228441fe930704963dc429f805f03f64eec230856d092202e4031407d8792017c03e8491260e109c7b885230002002400d824b01723eb47db820d02365684a758e7080fb124498384271ee2148c00080090496006c05c8fad1f6e083408d94eb0036572c7b3401983ae00640b881c080db006c20a87b320b200a484e8e6080bf01cc036805f00d6563c1e480010012006c03e80331a3a08440a8407d80360004004807300da017c9e3806b07921f940238027003a101c9448d23171606d44df821103ca35649b49575045602546a5406d80be0004004801b00da01f41e693c721b611f40d385451866060c5d3407d80be563c036c05f278e017c0008009003601b41e6807d00da00047294083826a0874a2d809e80fb00cc6f38211066e37ba036c05f0002002412583fd079201b40ab84530a1e06d48b282b104920b3ca6a406d808a017c1e483fd073214dc2039289072e18b40ab910880bf01cc00080090052017c0368d19049e360a036c05f00020024014806d1bc6093c792406d80be124400080090036092c05c8fad041a01b41e98f710a4653aa036c029070a37dc02490d707e23a9202fc05f0942102c03e806d00d501f60dd805f80e60d0c00080090052006c02f8de31846309c024807d02d60aa4116821103ca10543dc87b10f6a1d7c7be86fd04b63ff40e180c9024901f60008de3070a435c13a405f80520004004801b008a0f4c02f8f712bfa148c61e82112796312a03cd58d1cc101ce00d800107120022035c001001200a400d821100d62fb46b6406b80d60004004801b042200dc0f283891aee345c204855100924d2c9b483b70456) (q (ReplayFast.packedGroup 6 0xa4001839b000202ac2c480031bce418417892b31b79012e0378047006e0004007804b06f6310c6ed8dd724f23784a1a90611b75018e00080ab1b89012e0018e38808f011c0078037006601bc025806302920004055821d20c20584108851314f5018e02584150f625784008800100c64184043927905fa098a031c58902ea50648308e868097021400080ab000601ec93c804b00c63bb476b84150a5e08443d987b120421e4483085b923ea384c25c88328097000405580031d823b34763837b03d9011e0198037001e0004025806524f2011c03780711ece501c8308eba80e30dec0428589082a50cc3d990210f2214bc8fa91b70b6212d4789406f80d6003a032c033001e00dc0258001008200a4783852f04224de47a893cb1e89012e00080ab000630bc77e8ed3042200a479092791e6e08cc23281cf0829011e00080ab1d92095c7784037806e000400780ad00822ac40238c431b59011e00080ad00822ac400183e0806f00cc0078001015a010455881f7006e01bc03d95e1008e3f0a01bc0370002092c31080ad00822ac40fb8029188250fc1db8082806f00dc0148001015a010455881f7000635ac7924037800202b40208ab10006174c01b806f00f657840088053082a012c3d89341039100de00080ad00822ac4032400f800200dc007802900e2345468c841524f21ecca128d2280e300cc01b800f00ea025c042837b0b124ff404a8415029205f43d88d631efa506429780a71a7a01c4a754095800202ac12b8d4e80eb00a40008d651afe49e419d400f801e343a038c20d01e9003e000800f012a0d0a007c001006e01c403a83d9029202141bd8589082a4ff4af087b90f62011c40787a9001e077caa7807c801f000401b807500e2052420a87b11efa029c2c487b9101e526c3d487b30f224084af08047001e0dec0429433092a125c9fe83d9014614bc8fa85b10c7a01f436085db1722146c35440a3806e01d40388149082a1ec47be80a704560dec0429433093200a4aa68d40812f00a40008d2f012b49e469c407d8bba05bc2744075806634d2039c555047a076a038c06f1a5100de0198003000235cc0388d5d082a00a43dc87b11ada203c93c8d77006e345a038c003001235440008d170032052493c8d770b121054af087b100223df40ba9419014e35c405d8d3e80cb000c176404b8002000c03d8de31e3e01c403a4033809600cc0398065012a01f400091e70052025c6d6409fa79637e204bc0010156479c03d8029280e14bc10893cb20c23a9a03ec0010156479c03d8095005237c400091e70052084412b8f491e9610543d987b90f624084396875f1efa509c8b183df0456418410e907f1d3e01f417581411ed5025600091e70615021e0148001015641841b34065800200cc05591e700f6012c001840503be00a468c802f06f20192039c0010156000c8f3807b00e600a46b6802900060512019c033000202b402081f707b2000c98b824b0c42020e03f8f9327c101f6014921f1d3d01d6001940700523a3a039c003061901be852800080b7186c31285432455012e250805b0816012c02d8029000249e4697406d801200048f3807a80b7016c035c3030001016e02d800123ce0196001831d0052357c12b8d6c80b70004abc80338002479c1a1401980060c6a004c0010006008c05880010006423c0114003806600a46d6803300120a5c0014009806601940048019142a00a402d81b11e09006601980010686080420a87b307aa43947b884270a460194259802900b6087483085070032046c9df40658002016c055803300f5017e8f38e7480b7000ca6781a9004e002c000829500860f5c0fb860929da4f6a019c00124f2000a017d40700523502005c21705e60db2004d0130001000e00090130005001e09981888007002415380012236000c000800900f64294003400380060024014800b1e1637dc7a994071d4a41849ec8d82801700a40048e5d0052000c004800b005e375c1fe8321000100be1fe802900023f7c29194eb041a141c097801984221072005c029000600240058dd727b23462005c003001210543d9870324a600a46af8b7104220cdc0e74003800600240c340038012002c00c802900063d340c08df4800700a420a87b1000605d472d4003805237cc0018d188017002c00cd1bf0001002e004800a80270dbc84d400b882a1ecc3818029001637d49298d188017501c20a87b11efa06c4014816b0c5a00040218b771a82002c115823d047e029c052813f008e030a005c02905ee085c5bb816b0c5a000402189bf040d0026000911b00be0024044802f006602dc02d40098002019488d802f0066002400c800107963bbc6ab8ecb1de6002c20a80130622373a032c001223600bc00c80651b3e3834a0390611d790196004802f003200cc20a87b320b2016c00083cb00ca02dc11593070016109c16b94390662418475c4065801200bc00c803300b602dc005851315b636d41198e428067000488d803300bf00bc00c8e6e8067000488d8033005e006471940338362000402f802f0032446c69b402f800201647c880068033002400c85a7005e10543d990592042016c05b800b05ae00cc78b8f131bb63b1c28986c102922a549738b208067169c00582d700020f2c98384270066427478d405b855a0002019c5a70002) (ReplayFast.packedGroup 6 0x473340d180023c42067c0011e1903260008d86818f00047ac40c38002313a060c0011b1102ee0008ee6816f000467b40b380023382058c0011c95029e0008bc881470004732409f800239a204bc0011cc502560008ca4810f00046984083800239aa040c001179501f60008e2c80f700045e24075800238f2039c00119f501c60008ec480df0004748406d8002386a035c0011d5901a60008eaa80cb0004754406380023ac202fc001197101660008e9c80af000474240518002395a025c00119d5011e0008d7a806f000479e403380023c0a017c0011e8500a60008cf480470004664401980023362007c0011ac100260008b7a800736bc000c0010012119c0074001806e4e1c014800100c6136c007800901a900060148019006e00240018de70076014426d8009001e000c0118000805300640008037001200bc0148033007a2f8c70091e71be100ce01b802f0032002400181b11bcd00be00480010066016401780ab008d00be000803300b2002400781f704360194017804783ce3732017c00103ee003c30583d100b204442d38bd701620a140404019806e4e1c00c8037005e012cb00800f0012011c02b828d1b75015e00083d100b2044426d800f07fe00242d38bd70c160a9489a80eb0d5a09146e1404b805e00dc0078009000600eca8d828d1b7900be00c803700964e1c017404b89b6003c00480010c1603ac8528dd28047008c30580eb1bdd006600c9387006d0066004800f0006011c8d98ddd0c160062023c029001e166c0048dd70c16506a00cc057003100de034805f0002012c8f38037001e4754055804107b200248b5811b00d6011c20a87b30f761cb43a283bd1b62042cad08b9b01e63692023c001001e00dc8ea80ab009601a402c83d90012000c6f784150d82011c1de82e880d7003c000803723aa02ac0048da680d301a402f804b006e10543dc87bb0ebe1d14004800123ce003c8ea80ab1b9a000c1ec8059022201042d38bd722d6046c2898e0b29320d8c02b80d918ae407c0ee81f104b20b14115931280d30004007803723aa018e0048da880bf000403480368097002417040378012343a017c00900c5006600780092366382a004c019005e012c004802f00d600dc00780310002017c20a87b100da501c1de8e2280db0004020800f00623d9c8b5811b1066064c75b406b805e0064035804ba70e012a035c06b00bd01a6224800e80bf00bc04b404b8372003a01bc02f0052003c018800123ce397a017c0190012012c017803b270e10ba017c009001e000401b817d005e017c1de84150f623df48f481411c3d017e004803702fa34d4017c037001200a4007800123ce00bc1de84150f623df4027d1e902823862017c04b00320024007803103be036c01740378012012c00c800100be10543dc87b1101e1ea40278059079e01a40a48333006d01a600080090032012c02f84150f6201a4020800f1e26501c0c98e8880d3358c0ba8d64809f00a402781751e0d017e014800f0002479c6af83bd0839012e00c80090052003c02f804b270e01a472092f5051a3852034c00f0002479c25081f3023604741648e828097012c02fc00f00021124004805f02fa08cc00c8d3502d602dc014800f006200048f3850b1b0a27640e9836313d21f6c1558bcc80bf0064004806b00020acc02c91e7079e35940a484150666011a025c03b0032002400785a700064e1ca04811d00d10066004800f00620064025806d007a017c0b1940880db012c000800f23aa00c4001831d23ce182c082404b8032000400791d5001200a4001805f007e012c5f1806d23ce182c0cd8be31ce501b6000800f23aa05ac2d38bd7187a182c10d81f3023609e416e404b8012017c000800f23aa000c02591e70c16066c20a87b11b3a05d46cb404b8012017c000800f23aa00a40ef802f082a1ec40ba8d7f095a002420a87b11efa000400791d5005e003c0258a3680bf53ec00740198002003c8ea80090062000c00c8d7700762f8c7999409023a0a3474c40198002003c8ea800902d6000c00c803b03b2003c01d802902d6000c00084152812047402f806d00b20f3c1468e9b1d2a0bc4360804680db003c001828d1d1d017e0078003024d00660048001001e47540018d79003201648f383cf1ae605243608415008f1ee43d8880f0f5200dea10807c8013002401b804700be035c7134065835201ca02fc03700120004007860b00f6022400191e70581011e0048046809704fc0d980a6806f01b400480371c62003c0188e35000201ec1e78e270466012c71b4047800638a201bc06d0012000400791d50006182c0cd8d5a8067002403d400f801e36d4000806f006e49e4019800f0002017c0be8e7a806f0004019824b0156003c03d8dcf07a249e4779823300b2079c777804b1de900ce0078e4300ca011c000806f23ce00dc7d783b700b2044401e816b001e2f5c0fb951b1c4200cc5f18e6e80df003c151406580ca003c7214065801e00040148065008202b45588e5c80cb003c69b404b86be0002023c00f1c660004852800f000202ac76540378006003c7284033aa9a4dcc821823d04fe4744562400f93ea00cc01b8001001e011c037804b00ca10543d99021236e01c493c8db680e300cc0078037008e01bc0258065005214bc108809f1be1019600080ab1b4e)))) (q (q (ReplayFast.packedGroup 6 0x1684ac0802900ff3ecc40c870104563df403f91f281230264021403f80b2010c04c80ce806f01e402c80310086001c8f39013007e01f401b80072026016403c8031008601940bf806b00ae018eac6806280cb031c067806501ba084c06f4037800e404c02191e700f201640188037007f00cc01f80ea806f010c2568079006200dc06280d6806f014c03c8037008612b409180b500760244073917a811f084c9be808f01cf1c0409f8f7d1f0608ac08c40b5806e01e409180590062001c0689253042a1c1c3eb80b51c8d00de02184ad000e404c8f380790062031c01b80c5a4a61134380407f827e046203cc043000e01fc0038079008a039a03cc0c500b200c403c810b001e03dc0a0816501e9039e0408105000e57ec02140c5810e010c0db800680ff03cc601807e80f3010c00380790192044406195fc80b3016403e407782824e5403b408d8816057c01b40778052563c0254059a7e201dc00380430062031402c806b02fe02340754059808601dc9f880c5000e039c07880f90282023402c40f9818a03e40028007011a00ba07cc123272a017a078c17f00d9039e021807727e203148f380e700b200bc002c49302461a94a4f91070fa60014395950881cf01dc02193f1018a494c0bf8123000e1c2438388050fae018c352949f23c60f7c21390330a4608542db40c5800e00c4062806b018e404cac780ef02c203aa062c0e7000e037406280f1011a00da078d58f00a103a6032958f00b1039e003824b0c42102c09f8141022e01941fc850b094210e48da85010d6e113c83640dd8236047403283f9235d031610a808e817707fc02540b58d4a478c22090c0813307440034077800e010c125862100ee03cc03fd5fd01f101de03b807f010e001c12586210086088c040806d01ce0144197826e811b09ac98c407f8086021c00383fd0816043a03bc00704961884021807700f3010c205815f000d01de06481112bf9016e9ca8028808701f402d804300ee01a40368095023a4e5203bc0a300b6010c03b81f5012901de0c88096808701f403c805b0146010c03b80508087001c02183d501e2109c1cb83e323d6026203bc053007601da03cc0072026025a02dc07900fe021c03e80310ba60354051805b012d01fe05d809500f2001c04390e5084e418403e8097014601fc8e78089823e01b203fc00d00a6435402c4079800e46e4043403f807e0e12012d43701b9004e1bd90c4800f00c405880d50026001c012816b00f6029c01c93c700a20eec03c8087287601d498d821301d101e69e38051020601e2012c013278e0094043800700fa004c205803900a2055c1dd84ad1f5e01d498d870126460e0c2858404804b001c00993c700a2009403cd1fd00e90096003801300fa4f1c02881bb012e0eec304802527e201b2012d3c700a2102c249816f0fa654a404140138026001c01c804900f2028c04b802503ea068c03a807d00da084c2518819027e08ac2d0809280f3174c003837b010e028c009809700b6123403d80a700720124041807900da4bac0a590bd0e1e1c44389858b0b1a416437e87df213a1394273842908561b1437b87e10f0a1c7c3e3877d05de043405f844b07760ae494f922e80f34184043405b891a4f140a4870f0e26416439687df09ce418403695290c024d1a00ac48d008e03d4204855121da427422183250fa5004e00380130112012403080a3004a02d403a821322a2128c03e813f02960054036402580b650ec8a8807c802b144409684a728563eec0aa8fd7004a03144fc91d908b5004e0038013010e47f402891d9003a4de2009c01300a23ea403a4013800e021c05180750026427c03e4013829214bc80a4007812a02c4009803d011202ec0288053000e101404b8079015601f40ab8077002901e602880d5007a50ec02d807d0f1e055c00ac3790145001e02880d5007a0054055807500fa4ef40ab87011efa16840034015820a035401e8faf28760edc03e860903ee016c3c7808d01460054380405b842a035201fc079006d00567be91f3027e53b420584a10a16141400a85010d9a16742f8844f0c5e19dc2c1401580a63df43cc91f31f0604fc11582b68027004c043805b01aa02ac05d807500a2025c03e852f0422168401f8053020a02040209061043a01b4137921f23320bac3878015041241fc3a381c5004e091c0ee884080b70c0c0434013810e02b4020824b0c4218240fb83d917b6016c03f824300260a0a05dd279012901a603480ba80ab0154055416f86fa02143b885872291059e05580b682330bdc08c4165823e54a43ea943682c707940e14161806a45f20abc05122fa01b20a8d0450145013e41a804e80d3050403440d381a655320a7c2170671053610d94f70199051e112818a820f14bca9340a98e56041c0544145865a1c3c90f4143a0c2000209ed3c7045d04e61e68236819b55b406641378352456a099c3d308d100b606a807500f6029c0164109aa4a0fd421140a99efa1cac0548369021102ee0cc80ba80d3052403440018002505a098c001075104be0008a52824f00045a5412580022d3208bc00117d5044e0008c5482230004629410b8002362a082c001178d03ee0008c7681f300046a940f78002350a07ac0011b1d03ce0008c0481df000467c40eb80023d0206ec0011ec1035e0008ee881ab) (ReplayFast.packedGroup 6 0x1c3c396934700d9006e0a0832d03f10066175810123bd003e00a800b801601d4057800b0c42143c09a8373044602740d081a501020fa40ae813701d9002e002809f001e0064125800500160edc86d85450306038c06a400b801e433c38886fd0e1e1e440058039009200641c7827300cd003e125800e8033092c055800b000a025400c83bb00a1006684a809e801702c4005801521a600640148c3f00e9006600a920501a900560038086801702c400e800701f6115400e8127036a012c1be800500e6001c07d804507fa049404290d300320f4c8758f710422148c8fc849302b2017a004c04904664d52003c00b0012001c04b8095002a006c0288a7f276e02c200dc0070016025c00491b30061005600380950062002c04b850b001212840148075219e1c3c00a91b300a100561ff93b701620eec406400b801200a42e9801500da036c0038031002a01b425680950012002c387870324720d1c03e400b800e02540828081001200c47ba822b043644b401391d700a229fc0054015800e025401a8105010201ec0538009005200c4090957f272a1c0438181411efa00cc8678f75076e01d4115821b225a009c3f28051005e002e88080b0801303540058009000e00c403a8095002a02c4a1d8a7f0272014200ac007012a00d4018850b020a020425084db07f210e482d91b50236022c3808f7d002a08ac00f400b8052001c119800b0426206404a400b800e32ac125800a80130024003809480130024005c029006a00b2004c097000e025406a801b006a001c018800b011652b4004400b800e00c400d824b0c4250ec05881b500a200a404287011efa573c7ba8ffd092608ac09f800b00d9006e014858900fa04bc91c90b7272a1c04036813f1efa00f47ba4007800a027c0128007012e00ec01b812f00fa006c04580a30e02479c7be805102ae47cc7c1813f007b08ac0844037a14a001a012c02523ce028c80980b1000e429403e92f501a601b2012d0130162001c0408025029a57dc06a4025800e001480980b1007a429403e81570102092c31085232ab2035430583ff019a0a9420686ad004a401a003c0ab006e0e2c003809f00fa01d41079375050e1c040288f7d23ce054201bc0b1006e028c80980ab0052479c03e807500a220d43878703012e00ec91b4037815601f4002809f0162404c04b803b003500ce01a80490df61c3cad24031812a028c01892eb0e1e1c0c019937500e900ce051809500624bac38787910e06052c0198ad9049618849ca904d02360474106803708720fe406a86b9053e135c0798538806f2b6406a80b10d72182c1364031806201b2019c0950062028c01a806d261e025a018c0a3006200cc04a803500520a34069802c8067129c04a80350052319c857812d0a2202c401983ff02f6135421d84330d5a04c404080290ba60cfc8949161081900ce06a943b005900c604b80310052025401a85d301b600b2018c09503ea00c409f807d025650040bc4031812a00a47fe87130fbe020c2469290805f00d4abf87050dfa1c047be82b902fe54348454029800a027a00dd2370e021ea47be801a804b10cca9d401b891a052413085d9241d00567ba80a51f0602ec05b400b85ee51f40494009824201b2002c03101aa005410a800500124f1c00a8007003a006c3808f7d012a002c0288f83241a001c2d185a1002a01240028009003a006c38286fd0e02143c1ee86670d9a04cc03a80d902c5002e00380050012143c12586090c420d5412085a30b42143c10b800b029e04dc0768132803b02ac14a815a8013005410a8007002a001402a801b0e023df400480a325d60252004c00900d9006e8268094802b021c00384910009003e0558094801300c406a800500124fc40558095001e1c047be85a11eea006c7fe400f9f6601d2004c005295a001c01880250012044cabd810b01d601141fe83c702da4c1c7b8843d2bfd00260128009000e003c1e38050801f001c1fe93071ee210d421e805108124a24aff820302290026004800f000a001c85780c9018202ac07d8049042216840128047078e123407a805d23b200543fe801d084e4a9487a4009800a001c0d682930012009409e8046804b00c406a8005005202ac0128007010e013410683d301463dc42919307084e200c0414029800a001c0d68086804b001c00290af0192001c00290af173206b409483d3009a08340678029260e10d47b880c30222014c0f2833503dd001603e803f00b201e40188043000e016c002806b01a203ac0a0811d2b1e031c12687410049001602d8079000a00bc03c805b007e00dc021800701d2037403b400580f2016c01f80590086001c02b80332b1e033c0028e4680b700fc01b80790062010c205800700c601ac0a0811d02fe057c02d4063807e00dc02c80790062010c0038071042603fc2d0958100c60192038c05702c2006201fc043007e01c49e3838480e300fc018804300e24f1c0754071807e010c02c807900e20284017d58d00864f1c0174071807e010c00393c7011900fe02184ad006e01e402c8031007e035c0388023041e01fa01fc043095a00dc03c8031007e048c047809101dd023e03c803f0246010c256808f00f200fc0918043095a00dc02c8019012348e40739394807f00c401f8091018d00fe01f8043095a00dc03c80070426)) (q (ReplayFast.packedGroup 4 0x1c5c3989509001a088c04d83e90031004600d8011002e006e2498589028a0f0400687312a11003e00780a28003007403e801b01aa04d48308075000a08a424785070042032c59180e106564e0412482bd001602ac0148233000a021400086d902d201b40518095016245640a581e506f61c3c53b82d914f10076830801b001e05ac014807504660224000806923d21c3c389872d0fbe035403680a30fda4d1c00680bf296a4cfc27382d106b61b1c8f7871f01ca018405c801c8037008c03a802b005200948f3801b070a41840df818e803701d4012801f0046479c01482110b1208cc00d9061009e2a6c037401f805202149018493003e01b2012c023008201d4015802520c200a41088589010a0004709920308c602241ec955500dd008e03a802b005230fc2c482330046006ca2c402b805230fc04280ab0016059c2469203005602ca013d06100d900960148589046601f400dc01b0022005e00b9198803f418400a400f81aa0054830801f001e022404a806d23aa124c0a0807501fa50dc041400f801e01f200fc00f00fa0124030801520c2166c11088170806003c0408089003a02e403684930282466405482d3017a1f4c1758209040e06ac1348153054a051c34e864f09860c4c317401da0c2166c110825d1646082411582eb014a) (q (ReplayFast.packedGroup 3 0x2c0414011aaf200341bd8005013e162404a8049217a009a007d1b90161002e82282330015003600a800d01a900060008096801b000404b8403000a0a8409d82210b3645ac04e89bb004202e410295ab04920afc288881708064b02005c7130fbe1c5440786c1029250848534001802a002c000849f0019002e06a800b0286004400780290b1202143b887fd020e020a005c00b00190046006800121a602c2007c001001a434c1bd80b0801b003426d9061005201f40368011001d00368308029014601b400680950952020a006d06100fa022403680a3000200a4042804123aa02b48df80d5016216241bd80130396) (ReplayFast.packedGroup 2 0xc00080050145000600680010a5e001a000c0010a1600542008029027650bc27584270d3a001c006858923ea1e5440285b0800f00540078000800b001c0438005000201d48dc80110161001600680050016027c2c480090d82020a005c005013e092c04a80ab00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34706 : (runProg 6 (evenMask 217) (s34706,get4 s34706 0) p34706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h48 h56 h71 h74 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1077 85),(R (R Z4888 u8 8) u48 48),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1940 101),Z6312,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2857,(R Z7158 u71 71),Z2857,Z2857⟩⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨Z1251,Z5221,Z1251,Z1251⟩,⟨(R u108 Z2271 108),(R Z6730 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3111 57),Z7333,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z630,(R Z4396 u48 48),Z630,Z630⟩,⟨(R u94 Z1528 94),(R (R Z5734 u48 48) u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2430,Z6871,Z2430,Z2430⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩,⟨⟨Z809,(R (R Z4659 u48 48) u56 56),Z809,Z809⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6081,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2697 116),Z7006,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1131 85),(R Z4962 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2093 121),Z6476,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z317,(R Z4164 u48 48),Z317,Z317⟩,⟨(R u27 Z1365 27),Z5357,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),(R (R Z6754 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3161,Z7365,Z3161,Z3161⟩⟩,⟨⟨Z680,Z4460,Z680,Z680⟩,⟨(R u94 Z1545 94),(R (R Z5849 u48 48) u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2537,(R Z6898 u71 71),Z2537,Z2537⟩,⟨Z3433,Z7736,Z3433,Z3433⟩⟩,⟨⟨Z827,(R Z4720 u56 56),Z827,Z827⟩,⟨Z1773,(R Z6112 u71 71),Z1773,Z1773⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7035 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3891,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1178 85),Z5065,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2168 u74 74),Z6584,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2954 57),(R (R Z7233 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z429 u10 10),Z4252,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1392 91),Z5475,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6777,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,Z7424,Z3219,Z3219⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨(R u27 Z1570 27),Z5989,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,Z6923,Z2584,Z2584⟩,⟨Z3470,(R Z7773 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u18 Z904 18),(R (R Z4792 u8 8) u48 48),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6197 u10 10) u74 74),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2794,(R Z7066 u71 71),Z2794,Z2794⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R Z4028 u8 8),Z141,Z141⟩,⟨Z1232,(R Z5120 u48 48),Z1232,Z1232⟩,⟨(R u108 Z2253 108),Z6664,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4328,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1425 91),(R Z5591 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R Z6840 u104 104),Z2401,Z2401⟩,⟨Z3277,Z7459,Z3277,Z3277⟩⟩,⟨⟨(R Z772 u71 71),(R Z4596 u48 48),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1624,Z6040,Z1624,Z1624⟩,⟨(R u116 Z2678 116),(R Z6974 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3551,(R (R Z7816 u104 104) u128 128),Z3551,Z3551⟩⟩,⟨⟨(R u18 Z992 18),(R (R Z4834 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R Z6232 u10 10) u74 74) u128 128),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z7116 u71 71),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4899 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1996 101),Z6339,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u116 Z2892 116),(R Z7165 u71 71),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5240 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2275 108),(R Z6736 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3118 57),Z7338,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z642,Z4412,Z642,Z642⟩,⟨(R u94 Z1533 94),Z5778,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2434,Z6876,Z2434,Z2434⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩,⟨⟨Z813,(R Z4672 u48 48),Z813,Z813⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6092,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),(R Z7011 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1141 94),(R Z4998 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2122,Z6536,Z2122,Z2122⟩,⟨(R u121 Z2940 121),(R (R Z7192 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z326 u39 39),Z4184,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1379 91),(R Z5401 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3181 u30 30),(R Z7371 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z699,Z4476,Z699,Z699⟩,⟨(R u94 Z1549 94),Z5955,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u18 Z2551 18),(R (R Z6902 u10 10) u74 74),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3439,(R Z7742 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4744 u8 8) u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1788 u39 39),(R Z6131 u71 71),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2758,(R (R (R Z7041 u10 10) u71 71) u74 74),Z2758,Z2758⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1199 u71 71),Z5090,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2193 u44 44),(R Z6598 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7248 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4272,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),(R Z5491 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R Z6785 u104 104),Z2368,Z2368⟩,⟨Z3233,Z7429,Z3233,Z3233⟩⟩,⟨⟨Z733,Z4548,Z733,Z733⟩,⟨(R u91 Z1585 91),Z5994,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2618 u52 52),Z6929,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3491,Z7785,Z3491,Z3491⟩⟩,⟨⟨(R u18 Z909 18),(R Z4804 u8 8),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u116 Z1847 116),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2801,(R Z7073 u71 71),Z2801,Z2801⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4036 u8 8) u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1237,Z5135,Z1237,Z1237⟩,⟨(R u108 Z2258 108),(R Z6713 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4344 u48 48),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1429 91),Z5616,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2407 u39 39) u48 48),(R Z6847 u128 128),(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3317,(R Z7465 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z776 u71 71),Z4612,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1634 94),Z6055,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2684 116),Z6980,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3569,(R Z7852 u128 128),Z3569,Z3569⟩⟩,⟨⟨Z1006,(R (R Z4852 u8 8) u48 48),Z1006,Z1006⟩,⟨(R u101 Z1892 101),Z6260,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2838,(R Z7132 u71 71),Z2838,Z2838⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z1108 18),Z4907,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),Z6454,(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u57 Z2916 57),(R (R Z7172 u71 71) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4128,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5276,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6742 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3138 121),(R Z7354 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4428,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1537 94),(R (R Z5798 u48 48) u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u108 Z2474 108),(R Z6885 u71 71),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3385,(R Z7664 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z818,Z4688,Z818,Z818⟩,⟨(R Z1735 u38 38),(R Z6097 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2714 37),Z7022,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1157,Z5020,Z1157,Z1157⟩,⟨(R (R Z2141 u10 10) u44 44),Z6560,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2946,(R (R Z7197 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z396,Z4208,Z396,Z396⟩,⟨(R u91 Z1383 91),Z5445,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6764,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3194 94),(R (R Z7376 u104 104) u128 128),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z706,(R Z4500 u56 56),Z706,Z706⟩,⟨Z1553,(R (R Z5961 u10 10) u74 74),Z1553,Z1553⟩,⟨(R u18 Z2561 18),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3449,Z7756,Z3449,Z3449⟩⟩,⟨⟨(R u18 Z890 18),(R Z4759 u8 8),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨Z1814,(R (R Z6170 u10 10) u74 74),Z1814,Z1814⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7047 u10 10) u71 71) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3996 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u108 Z2198 108),(R Z6607 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2978 121),(R (R Z7254 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4288 u48 48),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z5498,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2377,Z6791,Z2377,Z2377⟩,⟨(R Z3258 u128 128),Z7447,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z747,(R Z4564 u48 48),Z747,Z747⟩,⟨(R u91 Z1592 91),Z6022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2626 116),Z6936,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3512,(R Z7790 u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4809 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1854 116),(R (R Z6212 u10 10) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2805,(R Z7080 u71 71),Z2805,Z2805⟩,Z3741⟩⟩,⟨⟨⟨Z178,Z4052,Z178,Z178⟩,⟨Z1243,(R Z5173 u48 48),Z1243,Z1243⟩,⟨(R u108 Z2262 108),Z6719,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3074 u52 52),(R (R Z7281 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z608,(R Z4356 u56 56),Z608,Z608⟩,⟨(R Z1470 u30 30),(R Z5668 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2416,Z6853,Z2416,Z2416⟩,⟨Z3331,Z7481,Z3331,Z3331⟩⟩,⟨⟨Z789,Z4628,Z789,Z789⟩,⟨(R u94 Z1644 94),Z6065,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2688 116),Z6995,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3575⟩,⟨⟨(R u116 Z1025 116),(R Z4866 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1898 101),Z6276,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2843,(R Z7139 u71 71),Z2843,Z2843⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1124 85),(R Z4914 u48 48),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2067 57),Z6460,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),(R (R Z7179 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u18 Z1322 18),(R Z5309 u56 56),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R u37 Z2291 37),(R (R Z6747 u71 71) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),Z7360,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4444 u48 48),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1541 94),(R (R Z5839 u48 48) u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u57 Z2499 57),(R Z6892 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3401,Z7679,Z3401,Z3401⟩⟩,⟨⟨Z822,Z4704,Z822,Z822⟩,⟨Z1761,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1761,Z1761⟩,⟨(R u101 Z2734 101),Z7028,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u21 21),(R Z5052 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2154 108),(R Z6570 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2950 57),(R (R Z7228 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4232,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1388 91),(R Z5469 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z6771 u104 104),Z2348,Z2348⟩,⟨(R u94 Z3204 94),Z7389,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4516,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1560 27),Z5968,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,(R (R Z6915 u10 10) u74 74),Z2573,Z2573⟩,⟨Z3463,(R Z7767 u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u18 Z898 18),(R Z4769 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1819,(R (R Z6187 u10 10) u74 74),Z1819,Z1819⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R (R Z7052 u10 10) u71 71) u74 74) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5103,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2207,Z6654,Z2207,Z2207⟩,⟨(R u121 Z2982 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z5566 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2381,(R Z6821 u104 104),Z2381,Z2381⟩,⟨Z3263,(R Z7452 u128 128),Z3263,Z3263⟩⟩,⟨⟨Z754,Z4580,Z754,Z754⟩,⟨Z1606,(R (R Z6034 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2646,Z6944,Z2646,Z2646⟩,⟨Z3540,(R Z7805 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4819 u8 8) u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6223 u10 10) u74 74),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2821,(R (R Z7110 u71 71) u104 104),Z2821,Z2821⟩,Z3749⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,⟨Z1247,Z5207,Z1247,Z1247⟩,⟨(R u108 Z2267 108),Z6725,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R (R Z7286 u10 10) u74 74) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4372,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5696,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2425,(R Z6860 u104 104),Z2425,Z2425⟩,⟨Z3351,(R Z7644 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4648,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1659,(R Z6070 u104 104),Z1659,Z1659⟩,⟨(R u116 Z2693 116),(R Z7000 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3589⟩,⟨⟨(R u116 Z1035 116),(R (R Z4876 u8 8) u48 48),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1936 101),Z6304,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2853,(R (R Z7144 u71 71) u128 128),Z2853,Z2853⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1941 101),(R Z6318 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,(R Z7160 u71 71),Z2858,Z2858⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4096 u48 48),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1252,Z5227,Z1252,Z1252⟩,⟨(R u108 Z2272 108),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3112 57),Z7334,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z631,Z4400,Z631,Z631⟩,⟨(R u94 Z1529 94),(R Z5749 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2431,Z6872,Z2431,Z2431⟩,⟨Z3373,(R Z7652 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z810,(R (R Z4660 u48 48) u56 56),Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6082,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2698 116),Z7007,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1135 94),Z4979,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2096 121),Z6533,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4168,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u27 Z1372 27),(R Z5375 u48 48),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2307 101),(R (R Z6755 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3166,Z7367,Z3166,Z3166⟩⟩,⟨⟨Z686,Z4464,Z686,Z686⟩,⟨(R u94 Z1546 94),Z5860,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2541,(R Z6899 u71 71),Z2541,Z2541⟩,⟨Z3434,Z7738,Z3434,Z3434⟩⟩,⟨⟨Z828,Z4724,Z828,Z828⟩,⟨Z1775,(R Z6124 u71 71),Z1775,Z1775⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7036 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3894 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1183,(R Z5066 u48 48),Z1183,Z1183⟩,⟨Z2170,Z6590,Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z7235 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4256,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z5479,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6781,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3220,Z7425,Z3220,Z3220⟩⟩,⟨⟨Z728,Z4536,Z728,Z728⟩,⟨(R u27 Z1572 27),Z5990,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u82 82),(R Z6924 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3472,(R (R Z7775 u104 104) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u18 Z905 18),(R (R Z4795 u8 8) u56 56),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6198 u10 10) u74 74),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2795,(R (R Z7067 u71 71) u128 128),Z2795,Z2795⟩,Z3715⟩⟩,⟨⟨⟨Z161,(R Z4032 u8 8),Z161,Z161⟩,⟨Z1234,(R Z5131 u48 48),Z1234,Z1234⟩,⟨(R u108 Z2254 108),Z6667,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4332,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1426 91),Z5595,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2403 u39 39) u48 48),Z6842,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨(R (R Z3285 u48 48) u56 56),(R Z7460 u128 128),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z773,Z4600,Z773,Z773⟩,⟨Z1626,Z6042,Z1626,Z1626⟩,⟨(R u116 Z2679 116),Z6976,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3563,(R (R Z7817 u104 104) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u18 Z1000 18),(R Z4839 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1889 101),Z6254,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7128 u71 71),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3820,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4900 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z6341,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2898 116),(R (R Z7166 u71 71) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4116,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5251 u48 48),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,(R Z6738 u71 71),Z2276,Z2276⟩,⟨(R u121 Z3132 121),Z7340,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z643,Z4416,Z643,Z643⟩,⟨(R u94 Z1534 94),Z5782,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u108 Z2462 108),(R Z6882 u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3380,Z7658,Z3380,Z3380⟩⟩,⟨⟨Z814,Z4676,Z814,Z814⟩,⟨Z1712,Z6094,Z1712,Z1712⟩,⟨(R u37 Z2706 37),(R Z7013 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z4999,Z1148,Z1148⟩,⟨Z2134,(R Z6538 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2941 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z390,Z4188,Z390,Z390⟩,⟨(R u91 Z1380 91),Z5406,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R (R Z6761 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3183 u30 30),(R Z7372 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u94 Z700 94),Z4480,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1550 94),Z5956,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2558,(R (R Z6905 u10 10) u74 74),Z2558,Z2558⟩,⟨Z3441,(R Z7746 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4747 u8 8) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1791 u39 39),(R Z6132 u71 71),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2760,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2760,Z2760⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3984 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R Z2194 u44 44),(R Z6600 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4276,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R Z5492 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,Z6787,Z2371,Z2371⟩,⟨Z3234,Z7431,Z3234,Z3234⟩⟩,⟨⟨Z739,Z4552,Z739,Z739⟩,⟨(R u91 Z1586 91),(R Z5998 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2619 u52 52),Z6930,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3495,(R Z7786 u128 128),Z3495,Z3495⟩⟩,⟨⟨Z936,(R Z4805 u8 8),Z936,Z936⟩,⟨Z1848,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1848,Z1848⟩,⟨Z2802,(R Z7076 u71 71),Z2802,Z2802⟩,Z3721⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4040 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1240,(R Z5153 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2259 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z596,Z4348,Z596,Z596⟩,⟨Z1447,(R (R Z5634 u48 48) u56 56),Z1447,Z1447⟩,⟨Z2411,(R Z6848 u104 104),Z2411,Z2411⟩,⟨Z3319,Z7476,Z3319,Z3319⟩⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨(R u94 Z1635 94),Z6056,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2685 116),(R Z6981 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3570⟩,⟨⟨(R Z1014 u52 52),(R (R Z4855 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1894 101),(R Z6264 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2839,(R Z7134 u71 71),Z2839,Z2839⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1111,Z4908,Z1111,Z1111⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6455,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2917 57),(R (R Z7173 u10 10) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z287,Z4132,Z287,Z287⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5290,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6743 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7356,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4432,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1538 94),Z5805,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6886 u71 71),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3386,Z7673,Z3386,Z3386⟩⟩,⟨⟨Z819,Z4692,Z819,Z819⟩,⟨(R Z1737 u38 38),(R Z6098 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2722 u21 21),Z7024,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1158,(R Z5029 u48 48),Z1158,Z1158⟩,⟨(R u108 Z2144 108),Z6562,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4212,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1384 91),Z5448,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6767,Z2329,Z2329⟩,⟨Z3201,Z7383,Z3201,Z3201⟩⟩,⟨⟨(R u94 Z707 94),Z4504,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1554 27),(R (R Z5962 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u52 52),(R (R Z6911 u10 10) u74 74),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩,⟨⟨(R u18 Z892 18),(R (R Z4761 u8 8) u48 48),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1815,(R (R Z6174 u10 10) u74 74),Z1815,Z1815⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7048 u10 10) u71 71) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4000 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z5100,Z1212,Z1212⟩,⟨(R u108 Z2201 108),(R Z6608 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2979 121),(R (R Z7255 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R Z5505 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2378,(R Z6792 u128 128),Z2378,Z2378⟩,⟨(R Z3259 u128 128),Z7448,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z750,Z4568,Z750,Z750⟩,⟨(R u91 Z1596 91),(R Z6030 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2627 116),(R Z6938 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3515,Z7794,Z3515,Z3515⟩⟩,⟨⟨(R u91 Z967 91),(R Z4810 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6213 u10 10) u74 74),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2806,(R (R Z7081 u71 71) u128 128),Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,⟨Z1244,(R Z5176 u48 48),Z1244,Z1244⟩,⟨(R u108 Z2263 108),Z6721,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7282 u10 10) u74 74) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z609 108),Z4360,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5671,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2418,(R Z6855 u128 128),Z2418,Z2418⟩,⟨Z3337,Z7486,Z3337,Z3337⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4636 u56 56),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u94 Z1646 94),Z6066,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2690 116),Z6996,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3577⟩,⟨⟨Z1032,(R Z4867 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1899 101),Z6282,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,(R Z7140 u71 71),Z2847,Z2847⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1125 85),(R Z4917 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2074 57),(R Z6462 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2930 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5321,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u37 Z2294 37),(R (R Z6748 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3155,(R Z7361 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u94 Z1542 94),(R Z5840 u48 48),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2511,(R (R Z6893 u71 71) u104 104),Z2511,Z2511⟩,⟨Z3403,Z7680,Z3403,Z3403⟩⟩,⟨⟨Z823,Z4708,Z823,Z823⟩,⟨Z1762,(R (R (R Z6103 u10 10) u71 71) u74 74),Z1762,Z1762⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7029,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3881,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1170 u21 21),(R Z5053 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),Z6578,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2951 57),(R (R Z7229 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4240 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1389 91),Z5471,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6773,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z3205 u128 128),Z7390,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u94 Z717 94),Z4520,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1564 27),Z5972,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2578 116),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3465,(R Z7768 u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u18 Z899 18),(R (R Z4777 u8 8) u48 48),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨Z1822,(R (R Z6188 u10 10) u74 74),Z1822,Z1822⟩,⟨Z2781,(R Z7056 u71 71),Z2781,Z2781⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4016 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5107,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2222,Z6656,Z2222,Z2222⟩,⟨Z2998,(R (R Z7260 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z570,Z4308,Z570,Z570⟩,⟨(R u91 Z1421 91),(R (R Z5568 u48 48) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6823,Z2382,Z2382⟩,⟨Z3265,(R Z7453 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z757,Z4584,Z757,Z757⟩,⟨Z1614,(R (R Z6035 u10 10) u74 74),Z1614,Z1614⟩,⟨(R u116 Z2674 116),(R Z6945 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3545,(R Z7806 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z985,(R (R Z4822 u8 8) u56 56),Z985,Z985⟩,⟨(R u37 Z1882 37),(R (R Z6224 u10 10) u74 74),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2824,(R Z7112 u71 71),Z2824,Z2824⟩,Z3750⟩⟩,⟨⟨⟨Z190,Z4076,Z190,Z190⟩,⟨Z1248,(R Z5215 u48 48),Z1248,Z1248⟩,⟨(R u108 Z2268 108),Z6726,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3105,(R (R Z7290 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨(R u85 Z1487 85),Z5699,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2427,(R Z6861 u104 104),Z2427,Z2427⟩,⟨Z3352,Z7646,Z3352,Z3352⟩⟩,⟨⟨Z805,(R Z4652 u48 48),Z805,Z805⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6072 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2694 116),(R Z7001 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3591⟩,⟨⟨(R Z1036 u82 82),(R (R Z4883 u8 8) u48 48),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1937 101),Z6309,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2854,(R (R Z7146 u71 71) u104 104),Z2854,Z2854⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4892 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1957 u104 104),(R Z6320 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u116 Z2886 116),(R Z7161 u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4100,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1253,(R Z5228 u48 48),Z1253,Z1253⟩,⟨(R u108 Z2273 108),(R Z6732 u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3116 57),(R Z7335 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z634,Z4404,Z634,Z634⟩,⟨(R u94 Z1530 94),(R (R Z5770 u48 48) u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2432,(R Z6873 u128 128),Z2432,Z2432⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨Z811,(R Z4664 u48 48),Z811,Z811⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6083,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2699 116),(R Z7008 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1136 94),Z4988,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2112,Z6534,Z2112,Z2112⟩,⟨(R u121 Z2936 121),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4176 u56 56),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u27 Z1377 27),Z5381,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7368,Z3172,Z3172⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4468,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1547 94),Z5953,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2547,(R (R Z6900 u71 71) u128 128),Z2547,Z2547⟩,⟨Z3436,Z7739,Z3436,Z3436⟩⟩,⟨⟨Z829,Z4728,Z829,Z829⟩,⟨(R Z1786 u39 39),(R Z6129 u71 71),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7037 u10 10) u71 71) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1187 85),Z5073,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2181,Z6592,Z2181,Z2181⟩,⟨(R u57 Z2956 57),(R (R Z7236 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4264,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨Z2365,Z6783,Z2365,Z2365⟩,⟨Z3221,(R Z7426 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z729,(R Z4540 u56 56),Z729,Z729⟩,⟨(R u91 Z1580 91),Z5992,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z6926,Z2594,Z2594⟩,⟨Z3475,Z7782,Z3475,Z3475⟩⟩,⟨⟨(R u18 Z906 18),(R Z4801 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2797,(R Z7070 u71 71),Z2797,Z2797⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4033 u8 8) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1235,Z5132,Z1235,Z1235⟩,⟨(R u108 Z2255 108),(R Z6672 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4336,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),Z5596,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2404 u39 39) u48 48),Z6845,(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7462 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R Z774 u71 71),Z4604,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1627 u30 30),Z6044,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2680 116),Z6977,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3564,Z7834,Z3564,Z3564⟩⟩,⟨⟨(R u18 Z1001 18),(R (R Z4842 u8 8) u48 48),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1890 101),Z6256,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,(R (R Z7129 u71 71) u104 104),Z2834,Z2834⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨(R (R Z2009 u71 71) u104 104),Z6343,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7170 u71 71),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4120,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5252,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6739 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7341,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z644,Z4420,Z644,Z644⟩,⟨(R u94 Z1535 94),(R Z5784 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2465,(R Z6883 u128 128),Z2465,Z2465⟩,⟨Z3382,(R Z7661 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z816,(R Z4680 u56 56),Z816,Z816⟩,⟨Z1726,Z6095,Z1726,Z1726⟩,⟨(R u37 Z2708 37),(R Z7014 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R Z5008 u56 56),Z1154,Z1154⟩,⟨(R Z2138 u44 44),(R Z6540 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2943 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z391,Z4192,Z391,Z391⟩,⟨(R u91 Z1381 91),(R Z5414 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R (R Z6762 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,(R Z7374 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z701,(R Z4488 u48 48),Z701,Z701⟩,⟨(R u94 Z1551 94),(R Z5958 u71 71),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u18 Z2559 18),(R (R Z6907 u10 10) u74 74),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3443,(R (R Z7747 u104 104) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u18 Z884 18),(R Z4753 u8 8),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1812,(R (R Z6138 u71 71) u104 104),Z1812,Z1812⟩,⟨Z2762,(R (R (R Z7044 u10 10) u71 71) u74 74),Z2762,Z2762⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R Z5095 u48 48),Z1202,Z1202⟩,⟨(R Z2195 u44 44),(R Z6605 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7251 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4280,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),Z5496,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z6788,Z2374,Z2374⟩,⟨Z3251,Z7432,Z3251,Z3251⟩⟩,⟨⟨Z742,Z4556,Z742,Z742⟩,⟨(R u91 Z1590 91),(R Z6000 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2621 116),(R Z6931 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3496,Z7788,Z3496,Z3496⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4806 u8 8) u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6209 u10 10) u74 74),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2803,(R Z7077 u71 71),Z2803,Z2803⟩,Z3722⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4044 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1241,Z5154,Z1241,Z1241⟩,⟨(R u108 Z2260 108),Z6715,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,(R (R Z7278 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u108 Z598 108),(R Z4353 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5636 u48 48),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2414,Z6850,Z2414,Z2414⟩,⟨Z3322,Z7477,Z3322,Z3322⟩⟩,⟨⟨Z778,Z4620,Z778,Z778⟩,⟨Z1640,Z6061,Z1640,Z1640⟩,⟨(R u116 Z2686 116),Z6992,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3572⟩,⟨⟨Z1021,(R (R Z4861 u8 8) u48 48),Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z6270,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2840,(R Z7135 u71 71),Z2840,Z2840⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z1114 18),Z4909,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),Z6456,(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z2926 57),(R (R Z7176 u10 10) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z289,Z4140,Z289,Z289⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5294 u48 48) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2287 37),(R Z6745 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3143 121),Z7357,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4436,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1539 94),(R (R Z5819 u48 48) u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2490 57),(R Z6889 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3388,Z7675,Z3388,Z3388⟩⟩,⟨⟨Z820,(R Z4696 u56 56),Z820,Z820⟩,⟨Z1759,(R Z6100 u128 128),Z1759,Z1759⟩,⟨(R u101 Z2729 101),Z7025,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R (R Z5038 u48 48) u56 56),Z1167,Z1167⟩,⟨(R u108 Z2145 108),Z6563,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4220,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1385 91),Z5453,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,Z6769,Z2335,Z2335⟩,⟨(R u94 Z3202 94),Z7385,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4508,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1558 27),(R (R Z5963 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2568 116),(R (R Z6912 u10 10) u74 74),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3460,(R Z7758 u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u18 Z894 18),(R Z4762 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1817,(R (R Z6185 u10 10) u74 74),Z1817,Z1817⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7050 u10 10) u71 71) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4004 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5101,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),(R Z6620 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7256 u10 10) u74 74) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4296,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z5529,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2379,Z6819,Z2379,Z2379⟩,⟨(R Z3260 u128 128),Z7450,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z751,Z4572,Z751,Z751⟩,⟨(R u91 Z1597 91),(R Z6032 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2630 116),Z6940,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3538,(R Z7795 u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z971 91),(R Z4811 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1859 108),(R (R Z6221 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2817,(R Z7108 u71 71),Z2817,Z2817⟩,Z3743⟩⟩,⟨⟨⟨Z185,Z4064,Z185,Z185⟩,⟨Z1245,Z5196,Z1245,Z1245⟩,⟨(R u108 Z2265 108),Z6722,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7284 u10 10) u74 74),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z610 108),Z4364,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1477 94),(R (R Z5689 u48 48) u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2420,(R Z6857 u104 104),Z2420,Z2420⟩,⟨Z3339,(R Z7487 u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4640,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1649,Z6067,Z1649,Z1649⟩,⟨(R u116 Z2691 116),Z6998,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3578⟩,⟨⟨(R u116 Z1033 116),(R (R Z4869 u8 8) u48 48),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1901 101),Z6301,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,(R Z7142 u71 71),Z2850,Z2850⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4919,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u57 Z2076 57),Z6469,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4156,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5326,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u37 Z2296 37),(R (R Z6749 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3158,(R Z7362 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z673,Z4452,Z673,Z673⟩,⟨(R u94 Z1543 94),(R (R Z5847 u48 48) u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2516 121),(R Z6895 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3410,Z7685,Z3410,Z3410⟩⟩,⟨⟨Z824,(R Z4712 u56 56),Z824,Z824⟩,⟨Z1763,(R (R (R Z6104 u10 10) u71 71) u74 74),Z1763,Z1763⟩,⟨(R u101 Z2738 101),(R Z7030 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1175 85),Z5060,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2157 108),Z6580,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z406,Z4244,Z406,Z406⟩,⟨(R u91 Z1390 91),Z5472,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6774,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3211,Z7395,Z3211,Z3211⟩⟩,⟨⟨(R Z719 u74 74),Z4524,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1565 27),Z5982,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2579 116),Z6920,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3467,(R Z7770 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u18 Z901 18),(R (R Z4780 u8 8) u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1825,(R (R Z6194 u10 10) u74 74),Z1825,Z1825⟩,⟨Z2790,(R Z7058 u71 71),Z2790,Z2790⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨(R u108 Z2250 108),Z6661,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7262 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z582,Z4312,Z582,Z582⟩,⟨(R u91 Z1423 91),Z5575,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2395,Z6824,Z2395,Z2395⟩,⟨Z3268,Z7455,Z3268,Z3268⟩⟩,⟨⟨Z760,Z4588,Z760,Z760⟩,⟨Z1615,(R (R Z6036 u10 10) u74 74),Z1615,Z1615⟩,⟨(R u116 Z2675 116),Z6972,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3546,(R Z7810 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z989,(R Z4828 u8 8),Z989,Z989⟩,⟨(R u37 Z1883 37),(R (R Z6225 u10 10) u74 74),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7113 u71 71),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3752⟩⟩,⟨⟨⟨Z191,Z4080,Z191,Z191⟩,⟨Z1249,(R Z5218 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2269 108),Z6728,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7291 u10 10) u74 74) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z619,Z4384,Z619,Z619⟩,⟨(R u85 Z1493 85),Z5705,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2428,(R (R Z6862 u104 104) u128 128),Z2428,Z2428⟩,⟨Z3353,Z7647,Z3353,Z3353⟩⟩,⟨⟨Z807,(R Z4656 u48 48),Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6078,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2695 116),Z7003,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3593⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1938 101),Z6310,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2855,(R (R Z7150 u71 71) u104 104),Z2855,Z2855⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4898 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z6337,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,(R (R Z7162 u71 71) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4108 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5235,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2274 108),(R Z6733 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3117 57),Z7337,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z640,(R Z4408 u56 56),Z640,Z640⟩,⟨(R u94 Z1532 94),(R Z5773 u48 48),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2433,Z6875,Z2433,Z2433⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩,⟨⟨Z812,(R Z4668 u48 48),Z812,Z812⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6084,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R Z7010 u104 104),Z2700,Z2700⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R Z4995 u48 48),Z1137,Z1137⟩,⟨Z2117,Z6535,Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4180,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1378 91),(R Z5397 u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,(R Z7369 u128 128),Z3175,Z3175⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4472,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u94 Z1548 94),Z5954,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u18 Z2548 18),(R (R Z6901 u10 10) u74 74),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3437,(R Z7740 u128 128),Z3437,Z3437⟩⟩,⟨⟨Z830,Z4732,Z830,Z830⟩,⟨(R Z1787 u39 39),(R Z6130 u71 71),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2753,(R (R (R Z7038 u10 10) u71 71) u74 74),Z2753,Z2753⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z3976 u8 8),Z88,Z88⟩,⟨(R u85 Z1189 85),Z5076,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2188,Z6596,Z2188,Z2188⟩,⟨(R u121 Z2973 121),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4268,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1395 27),(R (R Z5490 u48 48) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6784,Z2367,Z2367⟩,⟨Z3225,Z7428,Z3225,Z3225⟩⟩,⟨⟨Z732,Z4544,Z732,Z732⟩,⟨(R u91 Z1584 91),Z5993,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u52 52),Z6927,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3489,Z7784,Z3489,Z3489⟩⟩,⟨⟨(R u18 Z908 18),(R Z4803 u8 8),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u108 Z1846 108),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2800,(R Z7072 u71 71),Z2800,Z2800⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4035 u8 8) u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1236,Z5133,Z1236,Z1236⟩,⟨(R u108 Z2256 108),(R Z6710 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4341 u48 48),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1428 91),(R Z5613 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2406 u39 39) u48 48),Z6846,(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7463 u104 104),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4608 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1629 u30 30),Z6053,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2682 116),Z6979,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3566,Z7835,Z3566,Z3566⟩⟩,⟨⟨(R u18 Z1003 18),(R (R Z4845 u8 8) u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1891 101),Z6258,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R Z7131 u71 71),Z2837,Z2837⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z1107 18),Z4905,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),Z6453,(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2032 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u57 Z2915 57),(R (R Z7171 u71 71) u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4124,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5255,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2281 37),(R (R Z6740 u71 71) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3137 121),Z7353,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z654,Z4424,Z654,Z654⟩,⟨(R u94 Z1536 94),(R Z5785 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u108 Z2468 108),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3384,(R Z7662 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z817,Z4684,Z817,Z817⟩,⟨(R Z1734 u38 38),Z6096,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z7015 u104 104) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,(R Z5017 u56 56),Z1156,Z1156⟩,⟨(R (R Z2140 u10 10) u44 44),Z6549,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7196 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z393,Z4204,Z393,Z393⟩,⟨(R u91 Z1382 91),(R Z5439 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3193 94),(R Z7375 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4492,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1552 94),(R Z5960 u71 71),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u18 Z2560 18),(R (R Z6908 u10 10) u74 74),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3446,Z7754,Z3446,Z3446⟩⟩,⟨⟨(R u18 Z887 18),(R Z4758 u8 8),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1813,(R (R Z6169 u10 10) u74 74),Z1813,Z1813⟩,⟨Z2771,(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),Z2771,Z2771⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3992 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,(R Z5098 u56 56),Z1203,Z1203⟩,⟨(R u108 Z2197 108),(R Z6606 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),(R (R Z7252 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4284,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z5497,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2376,Z6790,Z2376,Z2376⟩,⟨Z3257,Z7444,Z3257,Z3257⟩⟩,⟨⟨Z744,Z4560,Z744,Z744⟩,⟨(R u91 Z1591 91),Z6008,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2623 116),Z6934,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3508,Z7789,Z3508,Z3508⟩⟩,⟨⟨(R u27 Z945 27),(R Z4807 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1853 108),(R (R Z6210 u10 10) u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2804,(R Z7079 u71 71),Z2804,Z2804⟩,Z3724⟩⟩,⟨⟨⟨Z172,(R Z4048 u8 8),Z172,Z172⟩,⟨Z1242,Z5167,Z1242,Z1242⟩,⟨(R u108 Z2261 108),Z6716,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7280 u10 10) u74 74),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4355 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5666,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2415,Z6851,Z2415,Z2415⟩,⟨Z3327,Z7480,Z3327,Z3327⟩⟩,⟨⟨Z783,(R Z4624 u48 48),Z783,Z783⟩,⟨(R u94 Z1643 94),Z6064,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2687 116),(R Z6993 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3574⟩,⟨⟨(R u116 Z1022 116),(R (R Z4864 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1896 101),Z6272,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,(R (R Z7136 u71 71) u128 128),Z2841,Z2841⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4913,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),Z6459,(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2928 57),(R (R Z7178 u10 10) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4144,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1307,(R Z5296 u48 48),Z1307,Z1307⟩,⟨(R u37 Z2290 37),(R Z6746 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3144 121),Z7359,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4440,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1540 94),Z5829,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u57 Z2493 57),(R Z6891 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3390,Z7676,Z3390,Z3390⟩⟩,⟨⟨Z821,Z4700,Z821,Z821⟩,⟨Z1760,(R (R (R Z6101 u10 10) u71 71) u74 74),Z1760,Z1760⟩,⟨(R u101 Z2732 101),(R Z7026 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3876,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1168,(R Z5040 u48 48),Z1168,Z1168⟩,⟨Z2148,(R Z6568 u128 128),Z2148,Z2148⟩,⟨(R u57 Z2949 57),(R (R (R Z7201 u10 10) u74 74) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4228 u48 48),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1387 91),(R Z5466 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,Z6770,Z2336,Z2336⟩,⟨(R u94 Z3203 94),Z7386,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z712,Z4512,Z712,Z712⟩,⟨(R u27 Z1559 27),Z5966,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2570 116),(R (R Z6914 u10 10) u74 74),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3462,Z7761,Z3462,Z3462⟩⟩,⟨⟨(R u18 Z896 18),(R Z4766 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1818,(R (R Z6186 u10 10) u74 74),Z1818,Z1818⟩,⟨(R Z2778 u38 38),(R (R (R Z7051 u10 10) u71 71) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5102,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),(R Z6622 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,(R Z4300 u56 56),Z560,Z560⟩,⟨(R u27 Z1403 27),Z5550,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,Z6820,Z2380,Z2380⟩,⟨(R Z3262 u128 128),Z7451,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z753,(R Z4576 u56 56),Z753,Z753⟩,⟨(R u91 Z1598 91),(R (R Z6033 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z6943,Z2639,Z2639⟩,⟨Z3539,(R Z7803 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z973 91),(R Z4812 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1860 116),(R (R Z6222 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2819,(R Z7109 u71 71),Z2819,Z2819⟩,Z3746⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,⟨Z1246,Z5203,Z1246,Z1246⟩,⟨(R u108 Z2266 108),(R Z6723 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7285 u10 10) u74 74),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 Z611 108),Z4368,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5690 u48 48),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2424,(R Z6858 u104 104),Z2424,Z2424⟩,⟨Z3341,Z7643,Z3341,Z3341⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4644,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R Z1657 u128 128),Z6068,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2692 116),Z6999,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3579⟩,⟨⟨(R u116 Z1034 116),(R Z4874 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6303,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2852,(R Z7143 u71 71),Z2852,Z2852⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4930 u48 48),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u57 Z2083 57),Z6471,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2933 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1364 27),Z5342,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2299,(R (R Z6752 u10 10) u74 74),Z2299,Z2299⟩,⟨Z3160,Z7364,Z3160,Z3160⟩⟩,⟨⟨Z675,(R Z4456 u56 56),Z675,Z675⟩,⟨(R u94 Z1544 94),(R (R Z5848 u48 48) u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2525 121),(R Z6896 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩,⟨⟨Z826,(R Z4716 u56 56),Z826,Z826⟩,⟨Z1765,(R Z6105 u71 71),Z1765,Z1765⟩,⟨(R u101 Z2740 101),Z7034,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3653⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3886,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 Z1176 85),Z5061,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2160,Z6582,Z2160,Z2160⟩,⟨(R u57 Z2953 57),(R (R Z7232 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4248,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1391 91),(R Z5474 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6776,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3213,(R Z7396 u128 128),Z3213,Z3213⟩⟩,⟨⟨Z724,(R Z4528 u48 48),Z724,Z724⟩,⟨(R u27 Z1566 27),Z5984,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2581 116),Z6922,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3469,(R Z7771 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u18 Z903 18),(R Z4784 u8 8),(R u18 Z903 18),(R u18 Z903 18)⟩,⟨Z1831,(R (R Z6196 u10 10) u74 74),Z1831,Z1831⟩,⟨Z2792,(R Z7059 u71 71),Z2792,Z2792⟩,Z3708⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4024 u8 8) u48 48),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1231,Z5117,Z1231,Z1231⟩,⟨(R u108 Z2252 108),Z6663,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7263 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4320,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1424 91),(R Z5583 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,Z6839,Z2398,Z2398⟩,⟨Z3271,Z7458,Z3271,Z3271⟩⟩,⟨⟨(R Z771 u71 71),Z4592,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1616,Z6038,Z1616,Z1616⟩,⟨(R u116 Z2677 116),Z6973,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3550,(R (R Z7811 u104 104) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u18 Z990 18),(R (R Z4831 u8 8) u48 48),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u37 Z1885 37),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7115 u71 71),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3754⟩⟩,⟨⟨⟨Z192,Z4084,Z192,Z192⟩,⟨Z1250,Z5220,Z1250,Z1250⟩,⟨(R u108 Z2270 108),Z6729,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3110 57),(R (R (R Z7292 u10 10) u74 74) u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z621,Z4388,Z621,Z621⟩,⟨(R u94 Z1527 94),(R Z5713 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2429,Z6869,Z2429,Z2429⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩,⟨⟨Z808,(R (R Z4657 u48 48) u56 56),Z808,Z808⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6080,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2696 116),Z7004,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3594⟩,⟨⟨(R u85 Z1073 85),(R (R Z4887 u8 8) u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1939 101),Z6311,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,(R (R (R Z7151 u71 71) u104 104) u128 128),Z2856,Z2856⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34706 ok34706)
