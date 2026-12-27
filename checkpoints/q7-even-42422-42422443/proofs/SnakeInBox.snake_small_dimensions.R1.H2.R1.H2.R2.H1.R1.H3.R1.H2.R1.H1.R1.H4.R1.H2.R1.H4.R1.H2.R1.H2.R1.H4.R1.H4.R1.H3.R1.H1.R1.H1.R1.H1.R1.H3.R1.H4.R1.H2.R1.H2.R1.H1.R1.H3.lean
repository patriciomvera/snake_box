import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 7181033517) (lf 1135009370007896122) (lf 7181033517) (lf 7181033517)) (node (lf 110514274869385) (lf 135800021450778) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 9445804899425009385484) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767399558) (lf 3506547) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751766697) (lf 1144050654123114616) (lf 106114751766697) (lf 106114751766697)) (node (lf 7852433477) (lf 1153018270221000752) (lf 7852433477) (lf 7852433477)) (node (lf 2023651) (lf 122058944790596) (lf 2023651) (lf 2023651))) (node (node (lf 1253527) (lf 138548129792067) (lf 1253527) (lf 1253527)) (node (lf 16711622809) (lf 6346382606463792283672) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 693629114774667272) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492541) (lf 8781650074967428808752) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12953313437) (lf 878304193193394216) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 8265006138411358617658) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 8781343810401557757964) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8658034785) (lf 1153043558988234832) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 125357748478052) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679555) (lf 16577511494) (lf 1679555) (lf 1679555)) (node (lf 8523735147) (lf 8117360110635189665818) (lf 8523735147) (lf 8523735147))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466531) (lf 1116978479159509020) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 1044942877702815812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 15972810832) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426366930962) (lf 1035935126880305176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504365) (lf 9371657643955939688476) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 130851011411976) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 8560181070686570725444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075609) (lf 878297596391964716) (lf 15101075609) (lf 15101075609)) (node (lf 11806492703664571351088) (lf 1117018065336205412) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9076870068535266394310) (lf 792710505600253964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 9445804943405474496604) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 1135023667417153620) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 15838666860) (lf 13758931085) (lf 13758931085)) (node (lf 7449976937) (lf 999883785980477466) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269907) (lf 107212988088350) (lf 1269907) (lf 1269907)) (node (lf 1515671) (lf 109962706681900) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 135805256138832) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 140753461313646) (lf 974935) (lf 974935))) (node (node (lf 10537361549) (lf 109964250284060) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187765) (lf 9298167905236374257692) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 891787498379329544) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 8781650085962545086532) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6912598055) (lf 1135001673426501676) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 846775145363636232) (lf 680003) (lf 680003)) (node (lf 128108608659657) (lf 8191237151226128269324) (lf 128108608659657) (lf 128108608659657)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 1135030259721961539) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 990890336124108848) (lf 14966972615) (lf 14966972615)) (node (lf 8657903697) (lf 127555160834096) (lf 8657903697) (lf 8657903697))) (node (node (lf 954862087519223940) (lf 13422952515) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639541) (lf 123158725263456) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 1071984262649856104) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 8560181059691454447664) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832607389) (lf 109961767116830) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 1135017068535447592) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8781650052977196253192) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 8781641079862801956934) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89464347826477860678582280) (lf 1035935128759353396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172895966150788) (lf 16577036300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742819) (lf 1071933684510752780) (lf 7315742819) (lf 7315742819)) (lf 3522845)))) (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 1342104577880981538) (lf 954870336271843392) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 110514207752328) (lf 11812134960) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639781) (lf 108861986488346) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 7084346957107568115856) (lf 1116976280136253464) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134705007206597) (lf 990895278289027123) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 140750642741316) (lf 2056371) (lf 2056371))) (node (node (lf 1515673) (lf 702645114081869848) (lf 1515673) (lf 1515673)) (node (lf 105016045559963) (lf 1008916277895102488) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976408625308) (lf 8707556831907562078216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658419804) (lf 9445777897618454413360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15100797081) (lf 954870334661230632) (lf 15100797081) (lf 15100797081)) (node (lf 12819325087) (lf 9298167921729048674362) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611204) (lf 107761535320076) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304359002337) (lf 1071986461069115472) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 136352865214584) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695939) (lf 2023504) (lf 1695939) (lf 1695939)) (node (lf 8523735087) (lf 8781442897289941483546) (lf 8523735087) (lf 8523735087))) (node (node (lf 148437157003270) (lf 3539327) (lf 148437157003270) (lf 148437157003270)) (node (lf 11363716799950966136882) (lf 1008893187614048286) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167513) (lf 1071964475467087940) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043492070650799079562) (lf 711654512359882780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 900812294920142876) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 792708306576998408) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224522429) (lf 990899676335702084) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880251736216) (lf 864785695783780396) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559295) (lf 9150593983432754987092) (lf 17248559295) (lf 17248559295)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 8781713150650979549278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 909359) (lf 1026938375871692886) (lf 909359) (lf 909359)) (node (lf 1062970472097415308) (lf 15972884590) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657952873) (lf 1153006175592775706) (lf 8657952873) (lf 8657952873))) (node (node (lf 14161240211) (lf 94567664214060) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 864786795630952494) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 140749501890640) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 9445579739234849751088) (lf 2023639) (lf 2023639))) (node (node (lf 12684861595) (lf 1008892084880957468) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 6862945487022662680606) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 990866690986868744) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 9445777908613570691140) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503532199) (lf 878307492130979886) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 135798813491208) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 9445615748240659480588) (lf 128108608430249) (lf 128108608430249)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3359079) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477615) (lf 1035953267949748324) (lf 4362477615) (lf 4362477615)) (node (lf 184724396580942) (lf 1112511165563125808) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380159482921549872) (lf 107764756545596) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 5838725143) (lf 117657408987222) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 1135023663994601556) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 6493884492663606050824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 999895880608383024) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915351) (lf 963877533244899358) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401632412) (lf 6862999537914772619308) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598678076773038304280644) (lf 8781713103371979554824) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8658083965) (lf 9445732873716808532038) (lf 8658083965) (lf 8658083965))) (node (node (lf 128104447402121) (lf 864793392365174842) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736546106338197510) (lf 1112496869495832588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909419) (lf 8707854071681992327180) (lf 909419) (lf 909419)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 1342130966965370914) (lf 1026927930309902400) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 127556839309448) (lf 12617441340) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135037413930598604) (lf 127553684439066) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 147337511141389) (lf 3187075) (lf 147337511141389) (lf 147337511141389)) (node (lf 864788446912512144) (lf 783712106733486108) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1098999269653364932) (lf 1112516663926652988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 127556637229126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044376608787) (lf 878296495538143256) (lf 17044376608787) (lf 17044376608787)) (node (lf 9224227824150620029082) (lf 9150539907251877609496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 103363220307976) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792886373586534460) (lf 8560172059089269456956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537345169) (lf 1026913083346157608) (lf 10537345169) (lf 10537345169)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118569510) (lf 122055186694156) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358772929) (lf 8707863122861712195676) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 103365905588364) (lf 1008922874092453972) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794243) (lf 16577691740) (lf 1794243) (lf 1794243)) (node (lf 140203773452495) (lf 8117414153830718210074) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1216014783430770694) (lf 102263910064186) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 516153) (lf 783718703803252776) (lf 516153) (lf 516153)) (node (lf 8120967253) (lf 135802974240838) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 129757271130206) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 783712106397941788) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 900814493943431196) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 8707655911099364409352) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 1071964470836330564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 954870334929666092) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 9372081019704308629600) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032807) (lf 7305757406889440149516) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 9445804950002544263272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 104465417232550) (lf 1135024766928781398) (lf 104465417232550) (lf 104465417232550)) (node (lf 7449747535) (lf 1112496871911751728) (lf 7449747535) (lf 7449747535)) (node (lf 8657952817) (lf 8707908122574102265882) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147957893) (lf 98965710725172) (lf 12147957893) (lf 12147957893)) (node (lf 1368215) (lf 109963243552820) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 1062970465587003443) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 8191237171017337569328) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286285) (lf 1134992877333479452) (lf 1286285) (lf 1286285)) (node (lf 106115557138589) (lf 6862963506918730334248) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 1071931485487497224) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 999907975236288582) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15503581351) (lf 1135014320159031342) (lf 15503581351) (lf 15503581351)) (node (lf 1459221259480481796) (lf 1112518859460280328) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835670185) (lf 8560181039900245147660) (lf 136904835670185) (lf 136904835670185)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477609) (lf 1135032459752079460) (lf 4362477609) (lf 4362477609)) (node (lf 14698586323) (lf 1112516663121346608) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 122058407919676) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 123158389719136) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 1144031962760986710) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 8190984947447971807240) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 1153018270220681264) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671579287) (lf 1116979578335592478) (lf 10671579287) (lf 10671579287)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 6493947545257412608012) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 999920069864292432) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 128105521160329) (lf 954870335869190202) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 990868890009886732) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 8707863078881247084556) (lf 16040943843) (lf 16040943843)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 7315267629) (lf 1144021520621748288) (lf 7315267629) (lf 7315267629)) (node (lf 876611) (lf 13154312260) (lf 876611) (lf 876611)) (node (lf 9298226494919463764140) (lf 6936768489915630878746) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 417827) (lf 954848892573876252) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 891820486345408580) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 14764703824) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738740763) (lf 963877532842246168) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 7822131141761518780444) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 120955406614536) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180253) (lf 8781695117560772362300) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100780689) (lf 1116999921246863400) (lf 15100780689) (lf 15100780689)) (node (lf 96718788228421268288241712) (lf 1008923977697722454) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777063) (lf 140746884644876) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 8781695135152958406748) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 129754989961356) (lf 1035944475614822484) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925259) (lf 15570231400) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 9445615755937240875034) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 85771571781660) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123072213014) (lf 1035920282936459304) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 135804450734160) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 130857453863016) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 878304192388087836) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 8265006121918684200988) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 8781496930589865377800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513899808129212) (lf 8707854102468317904964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 124256760676515) (lf 1026927928967725100) (lf 124256760676515) (lf 124256760676515)) (node (lf 17248559281) (lf 806229004821676040) (lf 17248559281) (lf 17248559281)) (node (lf 7047258153) (lf 8707709956493916209164) (lf 7047258153) (lf 7047258153)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 1035951072684589152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647239) (lf 96762392371248) (lf 647239) (lf 647239)) (node (lf 7315726385) (lf 108863462883376) (lf 7315726385) (lf 7315726385))) (node (node (lf 810733705035399300) (lf 105562781081664) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515577) (lf 1008908580776837178) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1044957166320730163) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 9445615768031868780592) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345229) (lf 878296495940796446) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472861) (lf 900825489865179176) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668572) (lf 8781641045777941495816) (lf 140752589668572) (lf 140752589668572)) (node (lf 140203773386943) (lf 1153030364848586822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 26940786663433) (lf 878307492533633076) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1112473779751305228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129196200) (lf 990868890010124300) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277083))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524526737) (lf 1117019164512288870) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 1071955129416925232) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 140750105870396) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 126456924602470) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 1135032460087623780) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 9445363544462503018504) (lf 139103322218701) (lf 139103322218701)) (node (lf 9372081034554964132026) (lf 8781641067768174051376) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966841503) (lf 878296496611885096) (lf 14966841503) (lf 14966841503)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 693631313797922828) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590881) (lf 1153042459476590672) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1044936279962468488) (lf 1026922978950807610) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486430125394151096454) (lf 1112518859728715788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501035) (lf 8781695091172493295628) (lf 8389501035) (lf 8389501035)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 7181017123) (lf 1135014320964337722) (lf 7181017123) (lf 7181017123)) (node (lf 128106595147913) (lf 1112516661644951578) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 96767358402586) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767399556) (lf 3252619) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390276241) (lf 1144050657881211000) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510330785989) (lf 1153057306105086000) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023635) (lf 127556503011396) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 138551552508028) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 9150287705672744402968) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 8117261021547782684680) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889361469) (lf 9445732861622180626480) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15100797085) (lf 878307491728326696) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 1026930678686318650) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040516) (lf 9445426597056309575692) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 8658034753) (lf 1062977062656868432) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 125357748936804) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 655411) (lf 1794253) (lf 1794253)) (node (lf 7449960495) (lf 8191147086930162090010) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 1134992877669023772) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1112516664463523908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 17180917840) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501148690) (lf 1116999920173121560) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504349) (lf 6420223628153316507676) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 140746616209416) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719037) (lf 8707755023276515573828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075601) (lf 878300894926897196) (lf 15101075601) (lf 15101075601)) (node (lf 12953575613) (lf 1135032463845720164) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266394278) (lf 8117360102938608271372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 8707908159957497610334) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1155205) (lf 3342673) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 1144030866671910996) (lf 7449485359) (lf 7449485359)) (node (lf 15906611405) (lf 16577822828) (lf 15906611405) (lf 15906611405)) (node (lf 8657952877) (lf 1044919782925271066) (lf 8657952877) (lf 8657952877))) (node (node (lf 1728659) (lf 92368641548328) (lf 1728659) (lf 1728659)) (node (lf 2023609) (lf 954857688666898476) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 129754385449040) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 7231970450385677025328) (lf 2040055) (lf 2040055))) (node (node (lf 12684861595) (lf 954848892238331932) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 9371954881531346681884) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 8117459179931387346952) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634747998) (lf 9445732872617296904260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11342766243) (lf 1135014320024813612) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 74772159815688) (lf 1614019) (lf 1614019)) (node (lf 128108608659625) (lf 8560172032700990390284) (lf 128108608659625) (lf 128108608659625)) (lf 3260685))) (node (node (node (lf 9740061028098481635332) (lf 3424613) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719405) (lf 1135030264486920288) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 990888683031461936) (lf 16040714439) (lf 16040714439)) (node (lf 8657903665) (lf 129754184122416) (lf 8657903665) (lf 8657903665))) (node (node (lf 954862087519273092) (lf 13423370384) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543145) (lf 125357748519012) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 1112519965414375528) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 8707755012281399296048) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 109964250300446) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 8486529186987256873000) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8634112179769926238370) (lf 9445732839631948070920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9408965512754617893054) (lf 9445723866517553774662) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10920940896786848227336) (lf 1116999922052169780) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1630279) (lf 1112485874379390988) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 1152998479011381260) (lf 893035) (lf 893035)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3309885) (lf 286727) (lf 286727)) (node (lf 1342130966160048162) (lf 963877535526600768) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1044945627757707400) (lf 16577331248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 10335420442) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1206988891270258692) (lf 3449251) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 864788446912544936) (lf 1143997877900525592) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804037) (lf 990895284127760444) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 13288210502) (lf 1859795) (lf 1859795))) (node (node (lf 12416393353) (lf 711652313336627224) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 1117002668952191000) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 8781343808202534502408) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8781713125362212110384) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953313425) (lf 963877533915988008) (lf 12953313425) (lf 12953313425)) (node (lf 17114325179) (lf 1026930679088971840) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 1153051255569743952) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 138551888470140) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794255) (lf 14764703795) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 9445525683944693301274) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 148439304486918) (lf 9664815171) (lf 148439304486918) (lf 148439304486918)) (node (lf 1387172460663054386) (lf 1116979578671136798) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120967255) (lf 1071964471440556100) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 130856648556636) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539944263818) (lf 878294296783290396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 6641602571436743295004) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 8117360100739585015816) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527069) (lf 999906875724660804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880251736208) (lf 878307491996762156) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 106115557171377) (lf 9150593984532266614870) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274597) (lf 8781442889593360089100) (lf 7047274597) (lf 7047274597)) (node (lf 3227907) (lf 9445804944504986124382) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3244381) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1035945575126450262) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 16577839214) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 8191345245313766752282) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147957907) (lf 107213927612460) (lf 12147957907) (lf 12147957907)) (node (lf 1564839) (lf 109962840899630) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 140754065293392) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 7305793455477668479024) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 1008913529384468508) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021037) (lf 7822176178857304195102) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 999873890375827464) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 8781713136357328388164) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11745419427) (lf 109964250431534) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 990890333439754248) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 891789697402585100) (lf 136904835899593) (lf 136904835899593)) (lf 3211535))) (node (node (node (lf 110511187370119) (lf 3408231) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605737) (lf 1035953271707844708) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1044931877552939056) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482652917808) (lf 108864268189756) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268893331) (lf 117660831580246) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 1144030863249358932) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 6936606350433440595976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 1044931877553176624) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228112411) (lf 1008893187278503966) (lf 4228112411) (lf 4228112411)) (node (lf 9298010295745849426076) (lf 7084360466799689891884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777378) (lf 9445795890026731372552) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841377) (lf 8781695123058330501190) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 101716705222793) (lf 878307492936286266) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768159698950) (lf 1112497969007476748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 8781641047976964751372) (lf 16040960235) (lf 16040960235)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 1035935129564659776) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 16577429564) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 129752707727386) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1206988891270258692) (lf 3219847) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 864788446778294416) (lf 837755302262030364) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1761367) (lf 1062952873400696883) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 129755660517446) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 8265105198911463276568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701903) (lf 107761266884616) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224768237) (lf 8781532987974186729532) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12953297049) (lf 1026927928699289640) (lf 12953297049) (lf 12953297049)) (node (lf 9371810785588751483038) (lf 9298276011418640646208) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777123) (lf 127552744914956) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 8781650099156684619868) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989985965) (lf 1008922877850550356) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925315) (lf 14899634270) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 882790194729222170) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 136348770959427) (lf 9731940489) (lf 9731940489)) (node (lf 466983) (lf 837761899331797032) (lf 466983) (lf 466983)) (node (lf 6510256153) (lf 1112516664597741638) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 130856782774366) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 783712101566103580) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 8264916049926136627228) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 8781442887394336833544) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 1153029265336959044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 1008900883859898412) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 9150621013826612281444) (lf 17248559293) (lf 17248559293)) (node (lf 7047274537) (lf 8117414146134136815628) (lf 7047274537) (lf 7047274537)) (node (lf 3383707) (lf 9445804952201567518828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (node (lf 1071961176731410598) (lf 1144031966183538774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 663631) (lf 891809487940640816) (lf 663631) (lf 663631)) (node (lf 7449747505) (lf 8781713113267584204826) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295441541) (lf 107214464483380) (lf 14295441541) (lf 14295441541)) (node (lf 2023591) (lf 864793392700719162) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 1062970470351863900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 8560172052492199690288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1548445) (lf 1135014318951071772) (lf 1548445) (lf 1548445)) (node (lf 139101174472885) (lf 6641611585233067819048) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 1152996279988125704) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 1044943972181082182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 1144021519413788718) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 1071955126732570632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425608) (lf 8707754992490189996044) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424537))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215908654132681343016) (lf 1135032463510175844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 1062946276330856496) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 127555966140476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 125353990381668) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1117015862554853472) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928845) (lf 8559919828922833928200) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816699) (lf 8191345257408394657840) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819095707) (lf 1144001176099864606) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425541) (lf 6936669403027247153164) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658083937) (lf 1044956066809086032) (lf 8658083937) (lf 8658083937))) (node (node (lf 828759099802173576) (lf 963877535123947578) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023044231) (lf 990868891822161932) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 8781650055176219508748) (lf 16846282987) (lf 16846282987)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 116561655914580) (lf 4094009357) (lf 4094009357)) (node (lf 876635) (lf 16577495108) (lf 876635) (lf 876635)) (node (lf 1135037413527748780) (lf 7231916395095520575514) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 417811) (lf 963856091828633628) (lf 417811) (lf 417811)) (node (lf 1108007568553951430) (lf 107764152664132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 14898937936) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404224882845128286226) (lf 1008913529116033048) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026797) (lf 7895918118056491204636) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 122054918258696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 891820483728162884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075613) (lf 1135014319756378152) (lf 15101075613) (lf 15101075613)) (node (lf 11806492703664705601592) (lf 1117010368754810966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608413863) (lf 6936768482219049484300) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124410592) (lf 9445777921807710224476) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 1117009265149542484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226382986) (lf 16577790056) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696787118) (lf 891797393983979546) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 96766755176584) (lf 85771571191836) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515699) (lf 1116985076229275688) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 122052099571763) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 140753058660456) (lf 991351) (lf 991351))) (node (node (lf 1279055281468424204) (lf 864776899690758172) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 68723570810909) (lf 1026930676673052700) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 882780299124572168) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 8781641078763290329156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 1035935128222482476) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 12013600776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 7305793435686459179020) (lf 66527500738601) (lf 66527500738601)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3342687) (lf 13355901063) (lf 13355901063)) (node (lf 130854635823270) (lf 1117015862219309152) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449862223) (lf 96765009854512) (lf 7449862223) (lf 7449862223)) (node (lf 8657936465) (lf 11811815472) (lf 8657936465) (lf 8657936465))) (node (node (lf 954848893111255172) (lf 105562780491840) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543157) (lf 1116994971833925690) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294557) (lf 1044957167327445086) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 891809488611885104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832607389) (lf 878297595452440606) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 1008916278968844328) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 9445723832432693313544) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 8191345269503022563398) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727649128457) (lf 109964250480692) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 9395658764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020815994978472) (lf 999876089399083020) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293467))) (node (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783081) (lf 1135033563021803622) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 1112519961656279088) (lf 5704933445) (lf 5704933445)) (node (lf 2007251) (lf 108864805060676) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 136349106659448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 1135043455203901560) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 84671522357256) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 9445723854422925869104) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 783718703467708456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 8265006135112823734324) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 8191048000041778364428) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590849) (lf 1044957166320730192) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8560118009301034123400) (lf 1026927929907249210) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466154191170060422) (lf 10335182874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742765) (lf 9445777877827245113356) (lf 7315742765) (lf 7315742765)) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 7181131821) (lf 1144021520219095098) (lf 7181131821) (lf 7181131821)) (node (lf 128106595131529) (lf 11811577904) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 103364428267546) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155211) (lf 3375481) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 1144052856904466556) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 882808893070671932) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 129755526299716) (lf 2056419) (lf 2056419))) (node (node (lf 10268893321) (lf 139647641542782) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 900814493674995736) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811278492) (lf 8191047997842755108872) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 8707908134668730171440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671562897) (lf 109964250382376) (lf 10671562897) (lf 10671562897)) (node (lf 17114341567) (lf 8486457139288823463994) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004484) (lf 96766418878476) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 8657838145) (lf 1071984262045827152) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 126457260564582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 1466448) (lf 1925325) (lf 1925325)) (node (lf 8523735143) (lf 8560081968405024210970) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154370567) (lf 3441023) (lf 3154370567) (lf 3154370567)) (node (lf 1482805) (lf 954849992085504030) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 1062957276212330564) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 122060555403356) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 6862945485923151052828) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025097375) (lf 7231916385199915925512) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224653533) (lf 8781541999571487998020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 864778000343957648) (lf 837764098019508268) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953575601) (lf 8265105231896812109908) (lf 12953575601) (lf 12953575601)) (node (lf 9076843046387410583718) (lf 8191147079233580695564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 8781695136252470034526) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 13221601413) (lf 13221601413)) (node (lf 385063) (lf 1008923977362178134) (lf 385063) (lf 385063)) (node (lf 14832738445) (lf 15972810803) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 1062934181703188506) (lf 7449976913) (lf 7449976913))) (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 1008900884195442732) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 130853897093200) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 8117414165925346115632) (lf 2089207) (lf 2089207))) (node (node (lf 14832345243) (lf 963856091493089308) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 8707754990291166740488) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 8707908145663846449220) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745435815) (lf 1144021519279570988) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 98415418146824) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8707745985290935238668) (lf 136904835915977) (lf 136904835915977)) (lf 3293453))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 1144037459983581280) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 1112510066051481648) (lf 16040845519) (lf 16040845519)) (node (lf 7047094321) (lf 130853695766576) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080579607) (lf 116557897359444) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 126457260146790) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 5682227753418909384712) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 8781541988576371720240) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 954849991749959710) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 9150611973642008690728) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8707863110767084290118) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 1135014320561684532) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504854511682) (lf 1112492471449255948) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960547) (lf 8191345237617185357836) (lf 7449960547) (lf 7449960547)) (lf 3408169)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 1342130966965370924) (lf 1008913531800387648) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1044945627757707400) (lf 12616958003) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 120956614574106) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147336437276676) (lf 3473785) (lf 147336437276676) (lf 147336437276676)) (node (lf 797232803100295312) (lf 756690508969213980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482325) (lf 1112510066856788028) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 120959567364166) (lf 1859763) (lf 1859763))) (node (node (lf 12416393353) (lf 878294296514854936) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 7896161310237346398232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034719) (lf 9445426594857286320136) (lf 53332690034719) (lf 53332690034719)) (node (lf 114852675792889672658288700) (lf 9445795912016963928112) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100797073) (lf 1008898684836642856) (lf 15100797073) (lf 15100797073)) (node (lf 12819226783) (lf 9150593972437638709312) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 9395896332) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969569) (lf 1153052355081388112) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 139651400097918) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925327) (lf 14765416540) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 7231970438291049119770) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 148439304617990) (lf 85771235647516) (lf 148439304617990) (lf 148439304617990)) (node (lf 12685090997) (lf 1144001176435408926) (lf 12685090997) (lf 12685090997)) (node (lf 6510272537) (lf 1112519962998456388) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 140752253354076) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 774704907143184412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 6862963500321660567580) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699514015) (lf 8191147077034557440008) (lf 140202699514015) (lf 140202699514015)) (node (lf 139104664527037) (lf 1044942872669454404) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008911880251703440) (lf 109962706640940) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953559225) (lf 9298194964217533874272) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755045) (lf 9445525676248111906828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 1117010364661170262) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 17181335680) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 8560280126788628873242) (lf 7449944113) (lf 7449944113))) (node (node (lf 14295441555) (lf 95667176431662) (lf 14295441555) (lf 14295441555)) (node (lf 1564823) (lf 1035923581471342638) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 1044956066809086003) (lf 14967070875) (lf 14967070875)) (node (lf 8658034793) (lf 882802289357127728) (lf 8658034793) (lf 8658034793))) (node (node (lf 121506572230797) (lf 1026906486276390940) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 6862963501421172195358) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 1044909887320621064) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985951) (lf 9445804930211334963268) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503515811) (lf 1026916381881040942) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 1112511162878771208) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 8117459182130410602508) (lf 136904835899561) (lf 136904835899561)) (lf 3244303))) (node (node (node (lf 110512261111943) (lf 3424615) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703017) (lf 1117018061242564708) (lf 3288703017) (lf 3288703017)) (node (lf 102157552558725185994768402) (lf 1044933531652653104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007733) (lf 12617121852) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 123154967126112) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 1008923973939626070) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441811996) (lf 630578719991365640) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 1062946276331094064) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375596059) (lf 1008913529518686238) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 7084387488397454164012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134568226422340206660) (lf 9445804897225986129928) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841345) (lf 8781713137456840015942) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 128105521225897) (lf 109964250529850) (lf 128105521225897) (lf 128105521225897)) (node (lf 127007486189767) (lf 98415686582284) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726115) (lf 9445723834631716569100) (lf 15906726115) (lf 15906726115)) (lf 3195179)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473729) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4094042157) (lf 1116999922857476160) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 13153894451) (lf 876623) (lf 876623)) (node (lf 1067481769849749676) (lf 130852219371546) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 434227) (lf 864776900026302492) (lf 434227) (lf 434227)) (node (lf 6376054855) (lf 1153024867290284083) (lf 6376054855) (lf 6376054855)) (node (lf 8121131109) (lf 130855172161606) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 109964250251288) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 9150548914451132366872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 108860778528776) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 8560280145480326545468) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15100780697) (lf 1035935127954047016) (lf 15100780697) (lf 15100780697)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 129751768203276) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 9445732885811436437596) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 129754184654988) (lf 1026937272601968724) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925339) (lf 15570108467) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 8560172040397571784730) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316510998665) (lf 83572548526104) (lf 97316510998665) (lf 97316510998665)) (node (lf 417831) (lf 864783497096069160) (lf 417831) (lf 417831)) (node (lf 8120868889) (lf 1153057307581481030) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 140752387571806) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 878297595318222876) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 7084333436405832597532) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 8117414143935113560072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 8191345268403510935620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 811043) (lf 1008913530458210348) (lf 811043) (lf 811043)) (node (lf 12953526449) (lf 9372081032898448162936) (lf 12953526449) (lf 12953526449)) (node (lf 66527500754985) (lf 8191201122429109239820) (lf 66527500754985) (lf 66527500754985)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3244383) (lf 10134560903) (lf 10134560903)) (node (lf 130853696299174) (lf 1026943869671735392) (lf 130853696299174) (lf 130853696299174)) (node (lf 6375989319) (lf 891809491229130800) (lf 6375989319) (lf 6375989319)) (node (lf 8657936489) (lf 103365904662576) (lf 8657936489) (lf 8657936489))) (node (node (lf 14295670937) (lf 102264246198330) (lf 14295670937) (lf 14295670937)) (node (lf 2023575) (lf 109963646206010) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 1062970466325332060) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 8707746005082144538672) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1810589) (lf 1144000076588236828) (lf 1810589) (lf 1810589)) (node (lf 106115557073053) (lf 6862972514117985091624) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821471) (lf 8560280116893024223240) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 1062958370958999622) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8486285992611741450374) (lf 837768496066019380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 1112519958971924488) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129425576) (lf 8781541968785162420236) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162395))) (node (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524526761) (lf 1144039659006836836) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1062946277069520944) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 129754989428796) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 125357412974692) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 1135030261064368224) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 8707493781512778776584) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 8560280138883256778800) (lf 16846250171) (lf 16846250171))) (node (node (lf 14966579355) (lf 1144021518340046878) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 7231817308207136849932) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083905) (lf 1062970465587003472) (lf 8658083905) (lf 8658083905))) (node (node (lf 1044936280432255142) (lf 1008908580441292858) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466157489772093634) (lf 1112510063635562508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 9445732841830971326476) (lf 1941613) (lf 1941613)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 117661167542358) (lf 7315365933) (lf 7315365933)) (node (lf 1486246157188972610) (lf 13288128563) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 7305703371390492999706) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482931) (lf 1008892088102420508) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 135802840023108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 15570108496) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404368998033204142098) (lf 1026904287253135384) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 8264852999531353325596) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664121374) (lf 127552476479496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 8117459212916736180292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953264273) (lf 1144021519011135528) (lf 12953264273) (lf 12953264273)) (node (lf 11806492703664705601584) (lf 1117015866312949856) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 131407143526599) (lf 7231916387398939181068) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410560) (lf 8781713149551467921500) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 15838576691) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712428351662) (lf 8707755000186771390490) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 107212853870620) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 837764098355052588) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 122057803939920) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 130857722298476) (lf 1040503) (lf 1040503))) (node (node (lf 1279072875734867994) (lf 878307490923020316) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 68723570745373) (lf 8265105201110486532124) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338141) (lf 8707745983091911983112) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 9445723865418042146884) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3154452519) (lf 1116987274916986924) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 16577003528) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 882782498147827724) (lf 8121032745) (lf 8121032745)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 1117015865977405536) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 135801497845808) (lf 778319) (lf 778319)) (node (lf 8657936433) (lf 120958090969136) (lf 8657936433) (lf 8657936433))) (node (node (lf 954862087519273106) (lf 107215269789760) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639465) (lf 1135009370343440442) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 1062971565098647603) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 8117459201921619902512) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684861581) (lf 837756401438113822) (lf 12684861581) (lf 12684861581)) (node (lf 139100905971885) (lf 1026930677478359080) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 8560289124092278980616) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 8560280150977884684358) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920940896786848227366) (lf 1026919680415924276) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8412634141899923931268) (lf 12013633548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1044912086343876620) (lf 1925227) (lf 1925227)) (lf 3326235))) (node (node (node (lf 7379454313395251101828) (lf 3424627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524493969) (lf 1144040762276560998) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132995625029) (lf 1153018270220443696) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 13153992772) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 136352529252472) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 1144050654458658936) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 6493947543058389352456) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8560289146082511536176) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10671595673) (lf 878297596123529256) (lf 10671595673) (lf 10671595673)) (node (lf 8523341855) (lf 1026930678283665460) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 8559982881516640485388) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658067553) (lf 1062971565098647632) (lf 8658067553) (lf 8658067553))) (node (node (lf 1044936280432255112) (lf 1035935129162006586) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8486466157489704943750) (lf 12013748250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478821) (lf 8781713105571002810380) (lf 68726792478821) (lf 68726792478821)) (lf 3522869))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 7181131823) (lf 109964250579008) (lf 7181131823) (lf 7181131823)) (node (lf 127556839325892) (lf 12013928496) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788191944845590572) (lf 107762474844186) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 106114751733905) (lf 963853892805378072) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916741) (lf 1112496872717058108) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 130855037943876) (lf 2056403) (lf 2056403))) (node (node (lf 1253513) (lf 139651064135806) (lf 1253513) (lf 1253513)) (node (lf 94905178124558541550665754) (lf 963880281621315608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 8559982879317617229832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68726792364093) (lf 8781695110963702595632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953313433) (lf 954855489308098600) (lf 12953313433) (lf 12953313433)) (node (lf 12819325103) (lf 9150539925943575281722) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 103363488743436) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002361) (lf 1153049056546455632) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 136352864755832) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679499) (lf 974928) (lf 1679499) (lf 1679499)) (node (lf 7449927727) (lf 8707655920994969059354) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985311) (lf 3473791) (lf 5301985311) (lf 5301985311)) (node (lf 1387141674337476658) (lf 963857191340261406) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8120885333) (lf 1112518863486812228) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 127558113624156) (lf 16980582645) (lf 16980582645))) (node (node (lf 6862900449933387776138) (lf 1144021517937393688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 7084306414808068325404) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 7305703361494888349704) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653501) (lf 9445624786226239815748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008893188419813520) (lf 878304193461829676) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 141300197744817) (lf 9150548947436481200212) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 8560081960708442816524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 9445777922907221852254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 516143) (lf 1026938372113596502) (lf 516143) (lf 516143)) (node (lf 15906480269) (lf 15973376110) (lf 15906480269) (lf 15906480269)) (node (lf 7449976881) (lf 1071941381092147226) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 94567664803884) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 1116987275252531244) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 135805658841168) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 8191201142220318539824) (lf 2023655) (lf 2023655))) (node (node (lf 10537361549) (lf 1008892087766876188) (lf 10537361549) (lf 10537361549)) (node (lf 103916399665325) (lf 9372080982320913285148) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 9445624753240890982408) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 8781695121958818873412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11342766215) (lf 878304193596047406) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 74774777298952) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 8781532961585907662860) (lf 136904835915945) (lf 136904835915945)) (lf 3326221))) (node (node (node (lf 1188972292462395396) (lf 3539301) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719401) (lf 1144037463741677664) (lf 3288719401) (lf 3288719401)) (node (lf 130856783569094) (lf 999897535378866224) (lf 130856783569094) (lf 130856783569094)) (node (lf 8657707057) (lf 140749300564016) (lf 8657707057) (lf 8657707057))) (node (node (lf 5838675991) (lf 116561319952468) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 1008922874427998292) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 76974940848136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 990888681219424304) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080595991) (lf 963857191004717086) (lf 2080595991) (lf 2080595991)) (node (lf 9298023808194401697948) (lf 9150620980841263448104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971973) (lf 8781695088973470040072) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841401) (lf 8781650087062056714310) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 128104984289447) (lf 1144021519816441908) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027664488512300269574) (lf 882803942651101196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255299691) (lf 8560280119092047478796) (lf 8255299691) (lf 8255299691)) (lf 3424553)))) (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 1342130966965354530) (lf 1026926277485690944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127556839325832) (lf 12617932860) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127393965) (lf 122056126218266) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147337511018500) (lf 3539321) (lf 147337511018500) (lf 147337511018500)) (node (lf 864788446912544912) (lf 774704907478728732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443416773) (lf 999902477677985843) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 122059079008326) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 774702708119928856) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 8265096191712208519192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 96766150443016) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672121417788) (lf 8117450201319434911804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15101075615) (lf 1008913530189774888) (lf 15101075615) (lf 15101075615)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 120955675049996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 8560289170271767347292) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 963886881576763476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695883) (lf 14764925020) (lf 1695883) (lf 1695883)) (node (lf 131407411994799) (lf 7305757414586021543962) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148439304618014) (lf 86870747275294) (lf 148439304618014) (lf 148439304618014)) (node (lf 1098981675520925874) (lf 774711504548495400) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120885273) (lf 108863664291910) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 127558247841886) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539877081226) (lf 878296495806578716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 7084324429206577840156) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 8560081958509419560968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 1062957271447371844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008911880117485712) (lf 109964250415148) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12953559217) (lf 9372063005305799114848) (lf 12953559217) (lf 12953559217)) (node (lf 57731273498665) (lf 7231970430594467725324) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 9445795942803289505896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (node (lf 131404458762415) (lf 1117010368419266646) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 882803945067020336) (lf 6376005711) (lf 6376005711)) (node (lf 8657952849) (lf 8707854079378573721626) (lf 8657952849) (lf 8657952849))) (node (node (lf 12147990681) (lf 107214061830190) (lf 12147990681) (lf 12147990681)) (node (lf 2023615) (lf 837768496401563700) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 1044956067815817308) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 8117450194722365145136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730843) (lf 1116978478823964700) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 9150539910550412492830) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 1062924286098538504) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985919) (lf 990900775847329862) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11745419399) (lf 1116999921649516590) (lf 11745419399) (lf 11745419399)) (node (lf 1459212463387459588) (lf 1062947927477813256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108474212521) (lf 8191246158425383026700) (lf 128108474212521) (lf 128108474212521)) (lf 3260687))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477613) (lf 1117018065000661092) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 1044931878560006192) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 120958896275516) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 123154966773827) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 1117010364996714582) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 8117197971152999383048) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 1071953475720052784) (lf 17114816747) (lf 17114816747))) (node (node (lf 52231030431771) (lf 1026907585788018718) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362592315) (lf 1008916279237279788) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777348) (lf 84671790792716) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 8658083961) (lf 9445795924111591833670) (lf 8658083961) (lf 8658083961))) (node (node (lf 128104984289417) (lf 954865384912748602) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 135799081926668) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 8560289126291302236172) (lf 16846266603) (lf 16846266603)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 1135014321366990912) (lf 3288702989) (lf 3288702989)) (node (lf 745539) (lf 13154803780) (lf 745539) (lf 745539)) (node (lf 1135037413930401964) (lf 140747824168986) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 483379) (lf 109961632940060) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 891820483057057843) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 140750776959046) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738724379) (lf 954870333587488792) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 9150593950447406153752) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 9127460872) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768189) (lf 8781641074365243818044) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12953297041) (lf 1116985075893731368) (lf 12953297041) (lf 12953297041)) (node (lf 70922862567473) (lf 9372081002112122585152) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777095) (lf 130851279847436) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 8707908158857985982556) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 1026937276360065108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794187) (lf 15570722920) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 8707745992987516633114) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879456909) (lf 107212585435160) (lf 11879456909) (lf 11879456909)) (node (lf 516135) (lf 1026913083681701928) (lf 516135) (lf 516135)) (node (lf 8120967193) (lf 120952453726259) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 129757942218856) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 837755301926486044) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 8264979100320919928860) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8560136001704948105224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345000124) (lf 8560280149878373056580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15235080355) (lf 1026915282369413164) (lf 15235080355) (lf 15235080355)) (node (lf 17248559289) (lf 1112466082901360648) (lf 17248559289) (lf 17248559289)) (node (lf 8121032805) (lf 8560136003903971360780) (lf 8121032805) (lf 8121032805)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3277151) (lf 11208302727) (lf 11208302727)) (node (lf 130854635831471) (lf 1026943873429831776) (lf 130854635831471) (lf 130854635831471)) (node (lf 7449731143) (lf 1112497971423395888) (lf 7449731143) (lf 7449731143)) (node (lf 7315726417) (lf 107763951239216) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295670941) (lf 107214867136570) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 954865385248292922) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555817045) (lf 1112518865097424988) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 8781532981377116962864) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861581) (lf 878294296917508126) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472877) (lf 7822257249148155150376) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821469) (lf 8707854069482969071624) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824415) (lf 1071965570347958342) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1384489) (lf 878304193998700596) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 806229005090111500) (lf 125908377215173) (lf 125908377215173)) (node (lf 1049465172316979368) (lf 9445624755439914237964) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783085) (lf 1144039662764933220) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1112518862144634928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 130854501072956) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 126453502009446) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 1144037460319125600) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 8781280757807751200776) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 8707854091473201627184) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579351) (lf 774711504212951080) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 134706081112293) (lf 7305604284502109274124) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067577) (lf 1071977664975962192) (lf 8658067577) (lf 8658067577))) (node (node (lf 1044931881915957384) (lf 1008913531397734458) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7896134315035445444742) (lf 1112516660705427468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742821) (lf 8707908114877520871436) (lf 7315742821) (lf 7315742821)) (lf 3391797)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 123158725681248) (lf 7315234829) (lf 7315234829)) (node (lf 1695949) (lf 13289021510) (lf 1695949) (lf 1695949)) (node (lf 7449960551) (lf 792718202181648410) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532083) (lf 1026906486611935260) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 1112511166905303108) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 15838576720) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426501156891) (lf 1026927927625547800) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 9150296715071022415900) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 129751499767816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719085) (lf 8191246189211708604484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100747921) (lf 783720902490964012) (lf 15100747921) (lf 15100747921)) (node (lf 11806492703664705568816) (lf 1035953272043389028) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171569856) (lf 9445795936206219739228) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (node (lf 401455) (lf 1135023663659057236) (lf 401455) (lf 401455)) (node (lf 15906480325) (lf 15839158380) (lf 15906480325) (lf 15906480325)) (node (lf 9372022478413690945710) (lf 990876586591518746) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237139) (lf 86871083409438) (lf 1237139) (lf 1237139)) (node (lf 1515687) (lf 864785696119324716) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 122053777408080) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 140753327095916) (lf 974951) (lf 974951))) (node (node (lf 1286299) (lf 109961632899100) (lf 1286299) (lf 1286299)) (node (lf 95509714830349899919622172) (lf 9371909845535072895004) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 8781532959386884407304) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 8707863109667572662340) (lf 2089087) (lf 2089087))) (node (node (lf 6912548903) (lf 1116999921515298860) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1112485874110955528) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 8117450174931155845132) (lf 136904835916005) (lf 136904835916005)) (lf 3195149))) (node (node (node (lf 891803995751907463) (lf 3375461) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 26941189365801) (lf 1135030260728823904) (lf 26941189365801) (lf 26941189365801)) (node (lf 909391) (lf 990888681219186736) (lf 909391) (lf 909391)) (node (lf 7315529777) (lf 122057602613296) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087250788484) (lf 13422952587) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 3825639449) (lf 109964048859200) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 1062971569863491678) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 8191246178216592326704) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 864777999202385950) (lf 14832345229) (lf 14832345229)) (node (lf 139100905971869) (lf 1117002670025932840) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8707863076682223829000) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099733975230) (lf 8707854103567829532742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920940892388331929608) (lf 1026927929504596020) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8412670170696942895236) (lf 9396215820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 1062926485121794060) (lf 7449976939) (lf 7449976939)) (lf 3490077))) (node (node (node (lf 7379454317793297612932) (lf 3473779) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783057) (lf 1135043458626453624) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241820741) (lf 1153019922709741616) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 120959433146436) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667218440) (lf 138548129915004) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 6936669400828223897608) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492573) (lf 8707863098672456384560) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671595665) (lf 878300894658461736) (lf 10671595665) (lf 10671595665)) (node (lf 12953575611) (lf 9298167918430513791028) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229124) (lf 8707556834106585333772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8658067521) (lf 1071978764487606352) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959808045) (lf 1116999922454822970) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147973) (lf 98416626106394) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 9445795892225754628108) (lf 68726792478765) (lf 68726792478765)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p37018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c09881351df606240c780db091622d446c804f88f23bc476c82e508a600ec02783cf10031f2c3a4c893103905ae0438e2b02da3c0c0b3816b190202146d68c7d1262154c77d8135117206540cd88b511b20b941cf8813101e222c4508801113e0ae40dd8245119a0954128861d071e1d244824931810e38ac0b68f0302ca10dc21790710a6a1ff446a830502a63b22456c7310a0904664568931126e029c10381ff023210747f0809082fb01444b5817d010a02ec64180731de2242c2a484b7095a12cc77d897112ce259435586d9090a1b541608403093d258604280ba91d31524778417d92c20146028907102fa23a24a2cfd50f7923a60288945010a36b464188ed116a12dc25684b311f623a447280f708de1aac83b849f0daa3b641ff88dea0ef0ef43a1c03b0e86023258ac5d1162941d625b88b4a0e703dc4de5071928a22e24dec46f093d25160438e2b010a36b421b8427026204cc09a90711d923bec39890150a021f547868ed908f2087c487c3bd011e1d0e1e7808b8f8e20344114051810e38ac0428dad19060064013808b00a204c409981351d923bec398872f030a0364786835d055a087c36c89b3137a12dc487405182ca320463e818b02fe0614484893b05ca1d0c44987cb20ee013e05580af00a2013c80c47d5810a36b421b84270076405476c4743810e38ac0428dad086e109c3df87d7011a000c01d811d1db212f480a8efa8a2720a444187cc811705fc83887d5190225544a886e1128a03dc289850b0116117c3a1889f1142203c0c58185127624241ba82e5073d022e83887d512aa251407b85130a16021c7158427086e141477d84bd010a36b44a886e1115a05946408c7f011610742f48743113e22844079073126e047c1c487d9061a21c418b818b0f9e24ec0578371073941ce83888ad010a36b421384370a0a3bec0438e2b097a022c20e8303040e41d47ed80ae8a27021c7158427086e141477d84bd010a36b48388947115a0594781817b0a260e241c6808b126e41cc103841c928b251c4aa8437085e14bc4a2850f1e0541c60438e2b010a36b421b8427026241c23eac7d520ef114c77847d582ca02146d687d511221ef483b800701191f560438e2b086e109c3e487d50156002408e811b097a0c1477d8ec920f3056c2825077810a36b40438e2b02ca022c3fe817f20e9022e4178831106a224444988710f7a1f2c3ec80af01560004004808b03fe046a83ac0871c5602146d68437084e141477d8135097a024449b8205083941ce0438e2b010a36b421b8427126241c628281351df541be22c8053012241b67ed80aa902f205c40c889c8ff3222c3fc480591422012835c1c504a20af40fa5069871a0942833c55b0ad14196043906386924082830c1c90b4941761c0905ca0bf15c434850338d860bfc819505d838a09ec128505b8d8640ca540ca810ee6296a82cc1c504a1415e1c7863894cb1e04532505581aa14027f2c1dd05723f943f1504f928e1de44a847fd8716413a3d8c7b10ff90aa614a82a8a0a71b14373875aa0a3228444247e990f21fa2827c087053e1bcc18a504d902622264458888a097021c0428e6f1c0a04d46c35049804e006437387370d621acc06f50478d5e1cda532c76f14c940ee043829f207541163738734a0871fa443c888ca0831fdc443503f8d661cda81ec7b1102d40ee1bf830ca07315742d2503790221fde44c87f68fff1bcc3af47b38f661ffc15c503590261f9e44587e690d3228443450338d4e1b5a43bc87910ed40c63738690a05f093416b502d8dce1ccc1158736a05703ec16b5029853e1b143798690855f0a741575027810a4096731821f1b09095e373875c84ab09541658256a047131c094473d82e605c4096829f061e19fc16b47398e7a19dc39c5021853e1bb4189501f8d9203bc237849ca03b1b0c3548b10a0371abc39d86850b01265e14f830c931b1ac439d4987931a265c2588986a0330dc4589c39f05723f9440745898d862c4a2c1c5830cf216227f0cfe1105d405e15e82cb03f140560aa848b0a01404e0ac8045013915fe35a857ea0231e441c2875e83f70bf40fd500f82a2403604280430139207e441881ea0170b2c1dd5009888a010c803c15f01391b7617d86dc9f8b01147e243f9878a0fe2802c6c316292c5e04280450882027a58ac2ff0db907f633b8687092103ae17e82a301d63f220fbc1f7057e07f2588c2ff0db52c3e5878b11162a129458b4b1386021b6a587cb0d1626129c5874b0d895612c458650038d521b523f5c8910fd540061de856700720f423d6c08f0f821eb440f83d09fff1f0c7fec87110991ebe3d787f09ff7041c06c4ff989921a423f6c8930fd93fde0298ff5848602b27f9c0ad1fa33f443f64ff1899a10ea7f7c1c303e93fb602680669fd717a4120820a9fd31a9c36c4fe785fa07d2412c89110493f9645087fe9fc71fac7f0c8910f793f7e02980ac9f9b0e443738fcc9fbb10541054fdb8f7a3f6644887c89faf041416b4fd591221f527e9c7d71fa3224c3e54fcf89ba1a743864fcd8d8a149c3c4875e9f97119431e4fc98d8e072416b4fc787161bcc1884fc588820f727e1c6c50c663f060e885a696cf16ac2dc8b669f7f07242d14fbd8b56156c2b54fbb81de12727dcc1ed03ce0b5a7dbc2db06320e627dac55b0b1d) (ReplayFast.packedGroup 6 0x433a86ec3b521a1039e02983bf0f6e1f2c413806500ce02ac05683e701ce0de40de8fe48f7f1efc86b50db8f6e1f2c03280ab21b303f40b281a6a1a3015486850d7843e023a4a3c40f128d43561d2824f0521434e2c585d6a18f02cc86350d180ae0b5a867d0c901b5401e04280b7088a401a7f2cc8100ca0ba47f25013887a021405b9012a19b119426085530a61432e10f8090a193008403c50c7810a11140ac803d013943161e189468f7720343dd408383de020604080170105430e38384e8a183013464050bf8d5e1cea85ec2f101b142ee2618690a173003c09047ad80761eb283ed07d08aa115c7bf50b7a0fe18d20f8c1f105ad200e3d787da85730ae440c88028faf224c3eb50b58da21e92859c7b72163224c3df4fc7878e10ea725c29f1f8d213642688711041379625984ea9af7392c6f281371af5392e09981391c9542be378875ea15b00fc03c4311853e0e2418850ab92f226ac13289a0a153025c46e50a7853e0c42852c69120fe0f2421d486d911621b2851c46f0d2142860aa81a890f721ec3395099a132048284fc043028e0304070509d860a340284dc3051c914266007820ea12f00141075095878610144a350938076159c3d65091909220f2847c47f09cd423609c908b88fe41da804c08520114226244848320fd42161e19084a10f122c27f5085808e0f82839c6c920e5420e0e28252861f0a7c187490589822412840d07f087526f636489bca0ff17cc2f88690a0fb3d9c7ab845b1ea13d9e228844f1ecd41162608ec7208a14d283dc54b09c941d60aa8500a0e303f406d4c7d8aaa31f2828c7590a69413e3a8863aa093154c80ac43d202940de376830e9fd30f243484fe18916036a76cc4151db13e56083807a9e1b11e427547c7901a1f1a781c13301213bee3a5863a9093224c4244ef1826e1524274449f8d92127a76cc30504193b1e26087511d8d3b262608ec78aa214d2762c6b10e6938ae01b808e9c471b24362852e9c33109420f8dad8b2e18e2641c15b035d320601b80668fb321c43ec4c7d8ea214d258ac04100fd1c5e38b87230d2127a602c840107f12756128863e92e7109420f85970c6925c61d483b705ad25ae15182a10065259e2a48de492cb165c1ff83f892bf0c1455e495d92ba257c2a185491f29257e4ae8f790a7a3e024aec5450a9e152c7b84955804e006c22380a2929f07c4085807e928f011c21e848b07b524ee0df8fb48a6f110405145338a6e10ac299493781e612723ffc6c507161ffa3afc6c50ebd24c637086bd0ed218a43a2418f810e0a7c0c7492d820e02ea494c0ab121701943e4c7c911221ed2484c2c1057a05ea482c5530a0923a602588d9811e1efc44987b700c922fe3e385e3101a20e641c841c916b0ef401d8469079e22c63a4883c914300ec437c08f103b11a41d6c7c7101a210a186c2f501b1063e1c4830c830710dc2138085031e068c0cb8505075a060c40e886f026e04d46cd486f9b4604cc762481d810e02144374183875a40ec0c7818b033a065c0d18947121224dc0c1804f103a1e3c25b894e903b24a44a38437010e10bc29a89550a2a3b1c1828e22830725443b288a103060bec3f8c38507750eb60c781a3032e067400c802707660eb402787f1209e253c36c86ab01b51b6636186d88fe31fc41d9804f084e063c0d18437032e14140c5881d0a96397240ec08712d622d44fa47f1831e065c0ce88b0831f23fc40e819b0342063c3f888bf1172021c45888d5116b044c70148b18032009c458481d91fe2074027877d11d922c61a080d8915f1b0c58a48ab8f82019c3dcc8830f712286827894e90df38646b881391c410cf619e8937065224b219ec32b067a269240ec3b32076021447f88d50fe221bc0c0881d0652227e11888c6903b22fc1d987f1086e021c2178e19103a05b447d8ec70f1e14d2437c8ed11fe10dc2138505117213841958ec4903b0ecc3f888ed2076235408988b9032641d23f8d03b11aa021c0cd818f117222fc19581131c311f5612881d10c691f4e828889e8ed71b0c7f44607a06e0aa2183c3011fd1060e4a3876b12a905f6308823482d70a5c183411986de0dd44ae87fd12e503fe40780a79142227a028c4bf02da0472027c16b02aa013c0b587d500a210bc21b80871c5603fc0b68f030a6a1ff40428dad084e141408c8113026604544588ec90e623c3410f85e3011e1f143e38859101a1fc441c820d014e107208ccc83009e10dc028842f010e38ac07f816d1e0614c4213816b0a0211bc63f85350a0a1b9c35886910df61f543fe80851b5a10e40158029126e023418287c51d922164398886f1e1a087c2f186070232159412a86330ac505ae02780871c5602146d68efb026a05ac474894682d73bec0278051085e10dc0438e2b01fe05b478185350ffa05ac0c8819702a63b248248305140227d44f484dd066227bc06b89d481ff013c0be816a809f05ac64080871c5602146d68c7d0032009c07f8efb03061f4c098818d033e068c06d848b115e242c027895e8fa7021c71580ff1df6060c0b5818d033224a20c1c16d0aa63c0a07fc16b010e38ac0428dad026a06340cf81a30332242449d892901ca0b941b9839f1026222c05d87d300c203fa0b5c16b117e014440e8183117120760b588bf00a222ac64080871c5602146d68c7d0032)) (q (ReplayFast.packedGroup 6 0x36406d86b9055d47a6153823d0b1618e28f3c6fb09c94796414884aa3c712541f351e1a1761a442f7843aa3bf15e488740e3806e038a8eec56507a1476e4188852a3b30f0c21f843aa3af17a441851d588ba43da8e9c1d700cd3f5e23f8fd6a3a30a9c2d990c0a39f17ac6d651b788ba46da8e6c2f50db1472e0618476a39308fc8e48fdea3730a9c2898fde81c711fc1e788230f8e46e206ec0e300360372859ce2b216632028e4c037238f1f2c85891c5842e023a8e1c213011d182621f85750afa0f5c85d85070c1210ea8e0c47922c946fe2678690a37b110c3088fc78e561c6485d8fc70d2146ee1c38878a373085c71551b782da02aa8dac7bd23673f6487c51b19fb63f7a8bbc04122ed46be7b38078a35b1c7c34851ab888646a6392861098fb1f143de87af1fb231f28d3c0b9234b01040839176a347253c3e590b10121468605b822d162d467e27586fb0c2146763de8092a337162c15351998f4a1e8c3738762a32f0e2c3798762a0bf15dc82f518da31a0f4241ac56b10ca20d27eecfdd21ed46563c38736a1f3117c87c5193883e10b430a519188de12728c7c0b3013d452622f9148a31b159430a50f38bd618527ebc1db00ce43cc1e7410d821a3f5a8c5c49901f5459625d9164a3131f1c0465187879e209440d5185904a0a9a8c1c10700f1460628d8857105545fe3588736a2fb10fc2bc8614a2f71d444b95179808603828bbc40100b201ea8a3c8810ea2451a8bac7510a5d03d616b80f181e203d401951739fb202aa8b8c7d90f9e02aa8b7c441201d45b623c83cea2d7008403d51698b2e0fd28b3c0b3201d459629e84e69fe311947f8516387b6458635a8580a2bf0164019515d886a22028add01f07ed441611f91050f9602b2882c7ed0bc608fc8828830a2b343cc1e8515781b61adc8aac2f3055d3fce11f8ff32089454e8a7820aa2a3434403c514f8fe620e28a6c441008a02728a5c151013545260258ff4a28f10d431a5145826a02428a1c559034d450605c83b9034944fe1dc80b9035944f62dc8066a27704fc8895139807611fc1e95137817207bc14851358c7e14cc2c5849307d144ce01d913188fe0f3a897c4bd023d44b62438690a2570ee4148512988f2036a849c13f2125449e2668880a24b1aa42df855d0b01448e3a887a0a24304147b3511f80820164200807ca2373f5425e911b023944767ea84bd0242446e00887a8a233163415351178096019288ac303041d444e0608128a1bb0e9486e5111806e0232856c1072159443e21e804709160f82886c03b079d442e24a8efaa213178c3d4510787fe43126d6c4631b594416009820aa207012c0555101844a38aa87fc10102120b5a87ec46307ed43ee2cc85d4a1f3012c12480aca1ef012c05650938182036a83ec08f000202b2828c23f015d41162f1823f041940de379838b061d3f960b680511f6f00240554fb58b2e0fe27b3c1e503d60b5a77dc05307cd3b1e02587bd1fb202b263ec0ad0016082a586c43d20c125967ec894f847e3f7a49dc04b113308fc0564897806e3f9239ec0870e79224e232904491230ef4849488b8be63bea441c03f129d22062328c7c90ff1194828487d8d7e24ea3a3c4b716191b3e35f8fb48b231afc2c8458f8d7e163a1e7c3bd079d0f4e1de83d2879b0ef41e643d1877a0f4235dc6bb0d9d1d1635e874687d71af43a243e9877e0faa1f2c3bf07c90a9e1df83e8852b0a5415342ab852a0aaa1f3c3bf07cd21ee1b78fb690f30a7c81b4863a0fa11347b3485d88c6259240cc4651d8d1f8640c87e0906f222c41b480d9116218a3f9c80d0fe51f7640687dc8fa320343e8446d912611b2418c8931061005644980148fbf21743ef486590f22192430c89910f5216644c889690a3226443048079132201a405c85910151eae44187aa9053220c41447a991221ea23d3c8910f4d211644888508ce72204339483790fa19ca41ac87f0ce511b6422846c883b20d420e483390661072418c831083920be41b841c8f5320bc20e40158f5200523d5c7ab00291e9e3d38014a1eb050404e842302513f7e22c8fdea0c301041ee43078d860c1a29bc0850a6d24c61bd8930a0731b1c830493788ea24da12bc6c504ad408e3639038a0231b14808501d810e408a801c6c320051b7636186dc96231b0c588412b810e04aa093c087024d04b6043812c825f021c09743fd878a0ff21fac3c507e91d6e362875a862b0a7c18a4313853e0c4a3b1c6c50ec51d76362875c8253021c0944477878e11da050c0850141028e04280a28137021404d46db8d861b6a36bc6c30dad1b5636186d487b70f0c1ed47618d8a1d822d2c6c70b493f063638fc08b4f1b1c2d345a18d8e16827dfc6c71f7d168e36385a287f70f141fd43f7878a0fda2b1c3c90ac50f661e183d887c30f0c1f043df87860f7a1eec3c307b906e615081b8813f021404f409d810a02727ddc6c91f75126e364849a89471b24251449d8d921272250c6c9094104661b981189f8b173480e487187863f1242bc87110ad43ce3a487b6a1e3118c21d50bb898a42ea877c1eb03ca05cc876c17105ad43ae24a841d07ce20c44498826a1d3107c2158500a1cf15cc2bd8690a1cb0f0c20783dc928f0f0c4a350e18aae0ee487050e384720a4a870c0b921bf055408381ae8f7f224c3df50cf820e) (q (ReplayFast.packedGroup 6 0x4c0e08691aea603213427552ff82120ed40d752fd879e213427352fb820e00fc1d283af076a47ac86880bf235d4be6223900c84bf00dc02590f701563204032837901ca097c0de8896a5ef042c97ac2ad01b14bce2298468836304c42119113018204b41c48425083e00fc0438c3b186e041c0ba80d901b63abc23c845d036243441568e7302723a9c96f8e831d3a4bc62a188b4836304c4211911302ea3abc22e803f0182041c0b8812d07120c0c0b28421010e30ec61b8033036246bc730823f015e1f2c3f68217041146be05c91aea5df178c10752ed884a108c213841f25da3a9c96f84450886154c7418e9d1b263adc234803b107a20fc85887b9011a023c0988225044e398473983af035206ac07e80b9222e3472976c42325da3a0c21f84411d6e3a746c98469107a20ec85888492276384425e8135011a024427480070bfe1ea2976c42325da44ec70852eda5da20f42348e9ca5db12f41de90b110624ba46c984470bc63ada975c04d07cd22c62a4847f08d222c41e752e9826a4b9e01d808ca06b0b8c81a52458c8a3ae230dc4472489184e30984250c354046373852120214b96266812a839700cc4b581cb05ad40d60f086eba06a0e7a374c6e90dd610ea1bdc37b07d54b8e120820ca5c3100c02c8fb4a5bf0f0c21e843aa5bb111496dc1590a012c463d187a10d4e2c423d6c3bd0f594b6637387890e654b5e372816aa5ab1b841f552d386620aa2968c76d06ea0e6a967c37307354b361e683bd0bfa1ea2965c5eb0c2d4b26373875ea4f305b425f927901554b1e05b80a0a58b1304232843aa587210c7ef4fcb8ea23f2a360c6c1079610223b1c3910ec506d62ee86fb0c2d06ce0da81b30fc9492692491128fcb07743f2856aa583135c1e752bf886a185295ec4c70a014aee7de87e590a21f9295cc4350a014ade30183d0a56b1aec8268398a56715446da52b18086057c05152af826213a2952c84308d14a8e2f785ed2523123c8965097808a08b42bc9096a4db051c8895175806e4a8a8b9d29108d144560ac91fea12f028c1f084fd0c3536e6263812c8d831b0494a8e549b6b11948ba4c93a2e61ed2360c6c11a21322e3f690b10bc6087c418808f0972001488a812c822f1fb485885e3043e20c4048808f022e425a360ce6b009a39b4229840f0d8236bc6458c9308d135ce20e8ffd09c9324e02383bf107620941f384951b6a324c3d4926d0bc611e46dc857907c1324e25c8c931ae649be09f8175222549b641e884910760efc3d485dd0bc636e42bc8611221e1bec2728db2992712e425e90491b65322e29d85490a8636cc6da84c120291b067368453081e10240238037009a16a494d808d011e04c4109821f1916152409a8469107620fc41287b9054e4304032858b03ae03f470280c101b647dc06c83d7090e0a74360926d191b1b0c2ea46c1809a20ec41283e70d82324c9524c8b808e39d42bc910f07c23234645926ea55b1eac3e052ab8af243ca954c7250aae1414953c4350c214a96026883b107e3f6441287b921ee02ac1f38245048e03a444b52a3811e4a6e858929b254320f4234529f877206ba94ec5ef0bda12242418690a53701343de87c1104a1ee403284ad07cd4a661dc8292a52f45cc41d529388a64a4c23448438fa2210a94ac0b7201d4a4e41d8fd922054a463dd88429fdb3fb4153528b889a4a2a947c72509fd47be43c812ea3a3113401b91ef23a14a36414883ea3a301343db882723a14a2e026808d0f7a1f0441287b923a10eb61d6808ea51312f44184fed8b5e3fb23facfd90fe94a1e1e2855f0aba00cc1fd83f908c224da942c5510a0942061e29080a507166c16b528188c20fe293fcfd924c944c601c9130a4fb1d241e7527b8bd618ea93cc7d11071200640083d0a2af01148ab52778d6e0aba93ac6ed214d49ce24a851aa3af115c8eb52718f76019a937c48f090e49b68f68614a4d7157434852698996132491f526783fa0c3a932c05308b202aa931c829106541c601c83cf00ca11e483851578182455c84f52618bc620c28fec40523f9497e3a88634a103118c840525d848602ba92dc23f0411496611f92578bc6082a907c12d241e04a27fac45f1fe9495617086baa4a709247ef52518a0a140435886e90d21493e379838b0eb949360b29102a4970e541485249871204b2923c8590e15491605a9243845a027a920c4d1099e48fe2ba857d0d2148f67fe841ca47705940575239894a0f9a91bc1cd0ac206e291ac401218948ce07b84a083e307a40f8523188b61ea2917c48523d948b623a849ea457052c914c0c10259489e21d812d0dea0c3a912c7b721624442911c0c3092e11da88cc457223148868f6843aa43f40dc097521da06e14e28fdc3bf23f548061e29200a4370594055521980ba0b5a7edc0ab1fb6023290bcfd9049202ba90ac4430e56123428352138bd63fc60438ff0a423141c096920f871221e2906d1cb0d21482e01d8567241347c40464fb588c63ed2903c54109c9481602180a2a40700f4059809ca40317ac87851ff888e02dc11680a0a39b1ab48e651fd887e15e483040838172020a2c6c4950b1947ee23f8742a3f311740b680aea3ef036435c80daa3eb155c282458d88ae16341f251f3811e47c604583d0a3df42c404751ed8bde17b434851c7807608fc8e38fdea3d7) (ReplayFast.packedGroup 6 0x1cbc34853a78ca63d2a9d2c5050a0210ec397871d090a3fa29a3c45d268d0996229889880c7018c13280a8a7230e5c9c852e38bd24b8a9d1c05900f94e8641d939f9fb2494a9cec05322314e6e18285e92239424684884e8a73304c4048539782ca03f40d4501d818244ec267901d23ee124406d539580b20fe29c9c55d0b414e46381833ea71f0ecc641c153035d1f6e10b8dc488330ebc641441782e60692008c417002210649c483050fb64e363d7820ea717055c114809aa7130c1409b8120a70f11140a69356a70b03140b88128a70702fc08180dea70304d408e4fff9ffe024295fc423257d3fb602083de85730a5c1bb82b89df700e441e883b107e1d2441287b91fda0f4241ac4591df5179e2ef85e710694dfe2f58443258a42bc21d51e980a63f6441291e9015920be2f1821d060a107441787d90f5e04849bec00f25dd4dee01c83cea6f3153c2345325880a418277dc8251fb2014c77d80ab09264c929bbc4b326754dd602682a6a6e708940475371a17613fa426c3cf109a13928c4c4e92312213a9b7c1352115212e425936d903e0f321d5c3ab05154dae3938612a51f13042a8928ea59b4b340485369806e45ca90cc05b24314d9e22083daa57b053495e53659fca1ef29b1c1331fc94d8602283e0a6bf025c11b43ad88d2084c1d6535d908211a2878c3c521e14d6e025845322061f2499d516988c645a29acc0ef093d4d5e01e809ca6ab165c2ea51738096114c8b98064a6a720fc23448d9809600dc46c5351954212c454e534f88b23bea9a6c6531f654d2e29d92f2a693131c89d534782da440a9a2c72b0e423afa9a1c44502b20282940c16101b92dae27a86b10e652cbe29383910ec1058e222816301452cb624f928109392cae5968b6b16560c645974b6b965a0c741918b6a9927012c6498066a667113c998c54308d12da62cb82510c712cb65968b69065e2db26cdc29f053a4cca5cecd9b26622e726cdd343043e08746cd5343a48a36a285ac72121694d060ad8368a67f392c31d533d81da05ea99dc03900c94ce601d808ea66f114c056490b88a6012c48580aca2f30a741519178a66b056c3948502a667056c1d9872906cd4cc611292449fcb3f547ec845d1fc94cbe2b890baa41300ec904532d886a10ac995c5930c714ca62ce83fca64f089c72a52459cc6088473a4b9da48a36525cdc7210d6a140a584c04b01512c1e5838b9b161212ac5854b9b895e12b45ce4b0797322c1c25b8b9aa647114c057531180a61164058525583b6347a922c2250446361a7dbc435084618425d5c69924a921d64448874912b201444a490f8076243a5d4c43508562e9e36386c50c692e96025806696bf016c1fc4b0f886210dc164805f12d525262e286da8e8f3f647ef40519fa6014227ccb0f09f21d1c25684a917511d1e5d384b3175513e625a8747095e2e921eac3d50b7216f45d043d596be16dc5ae41b19d3a06c4739815307aa42c441e92f309f23a0c21e8ea70a923a720d8cfb709f23a0c21e8ea71292384425e81b10882364c21f8eb71d3a108c113870701221f0c7fe84e90a9a14fc75d8eaf110249127dbc4f91d0610f475389491c2212f40d884411b2610fc75b8e9d02ca114c98881531ce6089c7db8090a6233a7422989491c224c8c1eac1b107aa13e4741843f1d6e11046c98c3b186e02340488037044a3474730810725f64c42991c16509f23a0c21e8ea7097a06c47dbc7bd1fb23f547db506d8cbe39824a4c1b107aa13e474184411b2610fc75b843d1d4e3a74211813f043e444c048817526461ef43e18eaf1ffa12ec29f84e9129217e43d441b189f23a0c21f8eb70882364c21e8ea7084604c409a8e110362087c8898d1d02ca4c8c01b808f009641b21eac3d509f23a0c21f8eb71d3a155444943d58a7613e4741843f1d6e11046c9843d1d4e3a74757844f09760f5499384e9103a4ca21eac4f91d0610f421f8eb70882364c7538423026204e409a8e731c2244ec02380c1043e06340c480d9025a036c1a383d515814ca63028090a64f211c42787c7011a024400385fb0f5113e627c8e9ca64b0594298532382ea117475752ed8f7a435a7dbcfb702394b367ff84e689f3114c27c508f8cce398227cc4f91d5e4bb4098908f107a42c442492e71b26111c222815d028e3adc7538e731c22152438384bd09d1423e27c8eaf25da4c3c0aa8ea689f3423c753815509f1423e61c8c35261e152425d883d107620fc8588fd90f72423c9668d930076023c9748e1103624c8612f8d1ca59b423c3a48849088e3adc966931f88fe1392966c4e32599423e424908ea63b113c98c931b907a4c3a98cc4bb089e20c298bd2611d6d4bb627c8ea7261e20ec7ec854925da05940558001116113e674e84431d6e13e4449c65b1d7513e674e8453087a3a0c2228d930076110c75b8e9d262e1ca47398227011e42c4322883d1d7211a427c85431d5d13e62228d93087a3a0c01d84431d6e1ca47398227011e1ef47ec872109f2109420f88930ea2059431d823d015d4c5e2218eb71d3a10f474184451b2600ec86b93158f8242c440f883d079e11a423c853b0a054c4e02982a6a62302e40d7450984be38aa281c50308461422987c54908d14c3602880030119186e01e861aa6171d0428e530985fa07e2983c3af051d4c1626681750a61)))) (q (q (ReplayFast.packedGroup 6 0x409a027c18f010a08d40278439084e1842027c387141e05f453682e7031e04644798085217227e4130823106ba27743c18699009e09a44e681c520d609442d4838f0d7629d444280a727a505f60c781190032009c8e6880502fa0c1c1b080d882fb063c21c8427010a05f2402c08504610e1e0c781190872109c04283870ff229b49ee82fb0db21aac4028611046d201600c802706aa03823fcd3eb11e50e1e08c88f3239a4fac5364261932209c43c1804e831f04644798285141e063c53890b913f2098418c831d13ba25348e680cf01ae4f64536426191e60a145078279139a0a0c4c882e304ba0e1c1308a6d0b7a1e0c3fc85f527e109861c3818f14e223cc1428a0f050626441718279139a097408c80850d4e1b542d482390bea1fe43ba826114e91fe61b88399102a09241cdc8770cd10e1e0c78a7111e60a145078279139a0dc4141899104ba046400c802706ba0d844ee829514da0c1c06c429585c616f434c87832569098608c8439085e1a9c3b586d5057a095c31c85c51441063e4798285141e09e44e6837105062644171825d02321dfc0c7839910261fe444493f714da47349fd418f8872109c37d8611062e4fc208cc8f3010a1d949f4829513f21ff453a8119217229c49fa828504f2283c4e68375126222a481e93db062e08e208cc29513f20e1c81d8a0f136e4efc4e68261010e40845388335031e04643fe8a750eca0e6c4ee82db0732203c053893087370a544fc8087070e0c4c33b8997057a0aba1c3c9b7052a27e43fe8a7527d21d9418b839b04ba0ec45078375100a4194538880713220b8c1cc880f014e4b5430e891d070e096c31281d114d1247640293e907360ec44db828b100f0a544fc906514e21ff453a93e911e610e4217827d0c76273430286291d79201614a89f90ffa29d447993e907360ec4507837504ba0c5c3b289dd05b60e64409880f0ff2029c402827d139a18a41bd866d0551201612e8a0f0ffa29d41ba876513ba0b6c1cc88130ff2021c154869f14e21bb418a838705150e6e4db90270736264413583b3141d0e6e4db902704de283c82e835f84c6273214ac295141e4fa4479808506be0a1411a435f852a283c9f489b7010a0ee41d98b9c852b201c4db831b06be0dbc4ee82db0eca0e6c40987f905290d7e40389b706360dbc1ca83030eca23cc4b0899105c609ac1cc880f1022201442c93cb14aa0d7c4b7829d087200a40c2817f123a12dc25984ad14da288451a8a470d860bd435693c9129211bc1b485630e2d0d7e52a831b06de0e547e7894d03220d7c48e93c9096e29b27e7c16514aa04c408981a925ae05ac53a86e301aa29c451a878727ad0d7e52a831b0eca0d7c53886e31f9e4f9a9e5c31b06de4f2c0c6896f022606644a653e781ae28d29e5d2d727ce05aa4b0c807279626dc479896104fa07fc4e653e794ea1b8c3c48a70a79723cc03a8a20900f23cc9f4880727ce4fbc40987f911124fcc53886e3102221643b293f504ba0a0c13c8991139a0b8c0de93f714da1e3452a8fcf146a1aac9fc85a927964fee9f689dca7f31f9c0ee53f78d2616f435d53f5810a08d29f9c765010a1e1c53693f106ba27745d585bd13220a0c11a53f1810a08e29f3c31f06320c7453889dd129a1e243c380cf14aa4f9c53653ef86de1d9404293db04694fb634f82a8a7b70974141839905c62642403c8f30eca29d49e988a9207a228c403839527da25340cc8a550f420d849ed53ed86de0c749f653e98eca23cc21c8427010e184430a8727204227e49f48a6d27ba1e1c3c98a0f14ea29541b793db129a0c749e988a31152201c81e93eda5ae0e6c08982e512de061448e53d38dca0dbc9e983eb139a187413c8254a7b7021c81089f90dca0dbc479819102fe24744b782e50a2a1d14454903d27b60e6a9f4c0870872109c3088727204227e430a876511e64fb450793ef129a06640c893e8a7df0dbc173831d0736204c40787f9111220149f7816b0cda0aa435d89dd0b7a28c44c853ef91e6044c4b7818d030a4fa29f6c439084e18443cb8a5511e606749f353eb834606749f4ca5527cf12dc48e53e5902e1c2a9f1c69905514f8617793df8d660aba9eec79505f61daa9edc31913ba4f245368319063a27744a680cf01ae4f6648e84b514694f5e2588a6ca7ab056c7f053d38c521dd4372837aa77f021c9df5027810a409c11a89b6a7030e1c31d52cf82ee05e48d750b9810e0d2c81047eb814e0faa07fc0ff259d08363f58fd5041a082420d90b8928b12f49c0894501213f863948504950300640138fe094cb29945405225806e012c9128066a7a3159490453cf8d5a4f2a7eec7bd1fb21f143d78fdc8dd70b8c37581dca79b05fc0cc8534a7970bd436d53c985ea1ab415753c788b247a29e2c35d0a0d297e3af8634946310e4213808505e208e415786b70d6618424a1c94314be138c51853c38872109c9e0c7270c2d4efe1c38996a77b1cc430b51a3801a02b2456c437084e154c0ad88ac947f085c8d149439286137c2708a3e9287250c26e8950a7770f141e39358a77323c44768032a76f1e1c3b547f185f61e3c3f853b58d5616229d9c1d104b14ec63aa81790a694466289911890b71f4442d4803897a0c149c4880325c54ebe3f68208a4e712ec93953ad84424eae09c8090a75320ec7ec893a8e5f) (ReplayFast.packedGroup 6 0x19147834f098cae196c78454178ca619947d6541588f20f32941c40311064a0c1fc54138c8a36aaa08c6571b4d4f169e286531bf94f1632f92e1213f19946fb4a75a13e051c22284c7191e4f1453a540f898e141aa06c0c1028e036a095c4c70255502e928843aa813051c3fc420f888a083a915c4c72455501e9d8812d019247b2a02c4bd026a13a2a01c3c50816238aa00c3af06d94ffe21184350c2d4ff623784908117024c04583cea7f7086c73b53f7897a12ec68253f58a7e15346b153f3875e0ee473c53f1876a07b414953ef845630729c6c4430e624e3461553e18d8e0ff29edc40700f9478622191e0a787110c308843509fd084620f82109df7013477d53bd897e1ea2918c4bb0bd248c2720c4bd097639029d8c2a3053e04b29cdc47f121d46fe26891bea71b10d42825389889e22c29c1c423086a18629b3c45122e948be9178506a6c30d940a18314a66b19dc3428584a6531b2407b82d6991b1b1c6465327a6920c52989c7a70f694bde221873102b624123b6c6af0b09105e05c8416870f1db41c3501d827e4072958c13727354a1e3409286a4f3117493c4ff384323fca386d0530e190a561388294a0fb114c83e4803842a200a4a2c13512894aa622192a8a51700dc9455157a2ae1fba8a3c465228d20161708804a55b12f49c449438262250a91dc5552761470e3bb93f68023004c008510b88b2442a781c2271e05462e1129326a12f00fc97b4b0f858e2c3a236c447212d016e02d918a87830f04236504584324112130c5ab04c1463601f9382a2db02dc9c5512788b24c4a7f1c22b278532de2319328992b155c99a487d82ea449a2d7c5af10f9323e22292b099130d4c9f04c0d8f260c1a49bc04526cd1fbe22093608f9f1b2449b4211885a185a052cc0d0f9e32242f58c45086a17740528731088600ec14b8299049208443f787af103e1f14973813122da141a644c0a518571cc4221822b0c2d30763988612981b3f8c6024bfb88864ef23ecc0b9075e0a4a107c4c721e102963e7820f08863034052803b052e0a6460e8bfb010e131c10d9201011e31143e285e927191f3e9ed8c2a8f57100c2d391cd0ba9083e01d83bd05360a6402987a70f7a470c606803b077a0a6c14c80530f561fbc3d3881b0f9e110c3ec85dd052e0a6410d820e8fb300ec8c647cfa7de4f6c65b441da476444a052c03b077a0a6c14b80a502663224647845d02da12fc09187d90f861f3c20e808f040247e2644d3db014a04cc6448443026213042a989050a021c9423c8c951cda114c2a788b4814b0ef414d829705324ab497387c50f7a1ebc7ea811b0242029420d8210a4b7131c0a285049fc700ec92d8fe323894fbe14c803b077a0a6c0298015104e1e9c41d881b08b20f3c91c92f28a3712ec28d53eb88f24f629f4d1f709214f9e09f81730ff20dfc0d45121807e03047ca8107027e02e403f80d905e207d220bc03f1f2a041c09f912121ba105a9edc03b2636308a9ecc03f020e424a956c29b053200ec95692e6a0af415c31a53d782e60e940d553d38aba170c7df52f5a1fe4bd29e5c5530a014d7601d931b88a622c292dc21724b514de0228536a5b3100483052d7898a48fa92dc2970532496a968c04d26754af62269374a56b050c1848173024d448695a807b224201f295ac05700aa04347b38080a23305d4266814302513e5601f8f949fef014c22c91191fed0c0618086d8a4e320f48f1526fa70a0b5a908c03f219d478e229930ea2eb00ec45850e58bee1ea286dc46924c220f2835c47f22c93f5e01c8fd6a0cb012c86d504186f206f481dc0e5112d409e0658032a003113c29f84689fd311e44874fcf88762e761e38fe896d7076c454900094eb11140af80c1098e48449364a71807222c2536c147018241c2534c65f1cd91b5635586d494ab4f1c3da4a47843e28d622691748d830ffc3604a21808e4392507c4cd24dd27e621f908493bb3f6444c49cd809a1f524dbc04d0f7a20943ea49919ffa4d724b7c7c10f722e924b0c453026a4444858931a929b010420083da9293206c4118fd90f7602b41338066923b111495e48f388ba02aa454d27110452056237849a900f12ec918463d869646ea31bc63d085a18da402d3e320822eaa3fec44701451fe606081268fab11548f147618b0a10fc2c0470d8ec21ffc1c28368870f1b849f292d086d71b8c386435f8d361b8c300870a84c3070431386ce831f10dc21781870a69060e17586ba82fb1f5412a411981ee05ea027c17d009e26dc08c8439084e18540c1417d809e10e4213861502fa29b408c87830eee1e043b78a0f14e2295453a90110dce291c5b584a7146905f602789b7023210e421391cd0c2a05f453893dd0d4e283c0c187750f0a29d452a87fd0dce4b6439a84fb06c5060e0428ebf043e36620bec4270872013c30a817d136e0464479842f0c0a060c0c78991050e09f42e38a0f139a29a431c877f0c4e3eca0c7c1830b52013c4db8605023247344ee869f0672109c21c861502fa097447982dd05523afc3fd877f0fd2283c0ee827f037a27320c1c04f136e181421384390c2a046436e8a0f0efe3afa0bec04f0872109c30a818314da05f43fc8a0e830705f4507804f136e0464479808527ba0bec8e681830db219dc5ce835f010e0e040cb831506d505f602789b704de)) (q (ReplayFast.packedGroup 6 0x6bc0d2855309de13cc0bd8467244d106601f810703de01e4010815501b2036c02a862f075e1f6420c8347052206942a984ef28420e340bd462f82aa47ac11c93f08a4b00fc0f7810700f2015c012801f0042020c06d80d923ee124414e91cd0d061a2c23892fb0b0e0a440d781a50baa1eac2ac85250c5e10ea8f9ce6d23ab196c73c50e5843e438e12390e304ba345c2d4803b009638ac47487ad121e1ef43e080fd1846309c2b28479104a1ee423f84a90496019c74c934f1d42075ca6092811d1647349aa50e38076023c22987c11142243c32d87b91a4612cc88b503b847a0a22817c56523e533862cd85d499b71b0c36287a299b30ee4a694247848e438c10f80b90772526c01d83bd011e114c3de86570f5a243c450853b21ca135c86f8ea6999b01642034247a1c6091c66648978a1a084c149828f03ae08f444b4ccd9a2e00eca4c83d110461eec3e3881b1fb20ee40258e2b00ce084c74e81d7199a0a2c2aa823d23aa3a6a667c21f1c55092e22f804b0f7a1f047ec87b9015602b4125806481db03b40d74ccd8ace00ec1e888230f76206c7ec804b00ca482c03380fd0262075c0d494bd0515225e0259225190204c43da81ab1fb252c2400d0d5205d143601d8e2b00961ef43e08fd90f72019403380fd03ae52fa076c0ed0355091e87183b90cae091c4008d1c848f438c12e82470076195c286424784ba091a286c08f0f821ee43de8fd908a619146228d6719c240ea123cccd121e11e41de803b011e1ef43d690b1107a439425c84530bee11a43e087b91fb2195ca6a823d048a091c2868c950aae05548748501084a18ec3a890371aba48ac9de8d068a1b012c055806502ca1434072881919b2336c44b4ccd8076023c858883d0f821ee43de8fd908a6195c1de8469121e1eb487284d71aaa3334667903b809643dc0558065048a091c81d50e3a96a4adc1dc81ef226e16a487153118e521e82871c3b9017217d48718ea108be4c44a698e98a623177c01d83bd08fe0f3c40d87a9100e12f474d8a0f1c15438e6128c29077202e411e808921c6435412694a9021a4c4474c855708314c46899881b02a63f649889140a56f0ee4a5a80b903de0a4c1099137047a4adaa5bc4031f2952d6a5b94b51a2d3ed623185971f6a2d7ca618fb8a96b52dca5a94dd8c8a3482a5ac21f26ba3464229803b077a023c3d687bd0bee1ea425c803b011e1ef4412890f08f2114c45085572942129468d934f02aa1d44a5a8d14a9b7117ca6cc24918fb31f404754d7a37e04baa6ac4532917023c3e287bd0f5e3f64a4554d38aae437aa68c7cd299f20a4885548ba91602b2a66c879206e1e82a65c5d70b16449a988c165262153260b281aaa747100c9d152b78076114c04787ad0f8a1ef43e085f70f5e3f6440f92b70159531e01d808aa97304348a8408b88fe04e404554b7a96e087c025803b1c56243c3e090b10f7220f403294b908fe3a62872c45321c9531623f8f76a96f087ca5b48018096084c01d8801047a0a2c0eb80670c064562400c03b08a643dc3018800a4fb20f423c927c9f6b118c2cb8fb50bb22d7c02e86d305ae530e12787530c6d52de01d808f0f5a243c2b28479192a52dca60c03b0f821ee4025806703ae0194858883d0f7a2094a5c80fd08f212a40aa934f01ba3a2c9e49354a97f06b414894bd82ca08f458454b78f821ee401d804b00ca03f4858883d0f7a3f642ab83b9297252dc75054bb82ca06a2125c0e506f2092c44b54b989664bcaa5bc45f0156059485054b592e61402a59c305026608348ce54b182ca02a20e5c1cf0395356e23f8d5aa95f00ec27f850508f204c4045414f898e053c282540f8296503aa3ed47d093952b62b291f0a957154ca4e518d893619ec2378103231a054c15754a99d3a4b8474554a7992a3afaa52c3050419528e2278543042e2282a50c44f0a862282095c1450255527e1d9814303510d161bf834510f152760aa8502a9371eb4a4cc5671d39525e263812e8c43188428c47d38d5e161a2f3c7d307d517962f285e6823f0c14099811ea92b0bbc16b54938cca3ebaa48c2ad01b9523e23f93012261523640d9130a917002c92b54898186124243fc553098221faa43c6471eed521618292e2a907054406c5481801e454aa3fc6330ba951f623780daa8f725c40d75479893e14e2a3bc6531a6151d63298f9ca8e712ec22783bd24c251a2a38c6571df951be94687d4a8db04340f88078a8d7195c77a5469907a4002a33c1f1021a0202a32c707026e13a2a31c78b04ad518639487a4a8bf07140fa545d87020eeaa2dd3df01b951663238ea0a8af05949a454558d6a12426a8c6471aa1514e24a8a1ca8a3191477c544f8c8a3b92a26c6451a65512e11e8636a89322c476e46f58dea0c4aa23c4bf0a3951162cf83fca8871d24898544180721134458543f8466323aa1ec35d01b94a162609284a877165c1fe54398eae1be2914c147245150de3298d96a86b194c6ea486190c221ac2d754338e924dea42fcfbd0d9e21a442f482f897e20baa18c6471bc150be970942d8cb23772a15c49101bd50a63a885510f45509e151829d01bd5096782864b1e15040e01f8103017e036aa11c10b055a4a026bfd3491afd4ade0058001256e082aa10c1490259507e32b941d9b4e4b84a09541b897a04dc41754198cae) (q (ReplayFast.packedGroup 6 0x2046668078912f114c10981530172041c1d781a5035e059429d92f310763f64057823d051d112610981ef112e39b4229803f007602e4083828d00f208f402480ad08921f2a608c7cb1fb21d2441d83cf09be4bca44bc21303de1f62405c07921ba0a4a088c64f1cf102960888e6d051234441098453007602941e8881b1046207c7ec87bb107e43dc5d2823d03ae0a2c9bc93f2814b0294229803b112e04c404690b11822202a44bc2130aca4afc0528c1d0096114c01d8c111cde202c8588749011a4ba41e78e0509be225c8894c1d8aca084c22192a921e639e432793fa8513022c73a41118222022c01d8153075e0a241e8881b1046207c7ec87bb107e464c74e80a5103e20fc0a992f30a764e3460e51939aca3e0c617c04b09b7445c22992f3015603f420ec53b29750a2674e82890aca0ebc0a9821327de529c2b2828927de347422985650426029401d83bd187206c4753880b21e61d2475c83cf0bd2136c418428981163ada088c111083a084c1d7828f047a00ec0a983d110461eec40d8fd90512207c41f8d1709df114c97980af0a76532220ec03b07a21d24109920909de029420e8c1d1d3204d468b8c271c16202c507845d1d353076229874900764c6c61746838d06124220ec3af02a630ac398938d083a17bc1b4818d059e4c9a277c749011613ba584d0ff035113be74f8453262510760a983af09de30746158731088615dc21a922e8223084c2b28111083a184c60e86fb0e4e054c1d78b08883b022c01d8e9f08a602348589312822304442b28213242e184c95f8c1d23261c9c20e4897a5e6059494b441d82620ebc9f884ef05260a3c0eb823d112e348c68b8d190a9a114c9798135107633ec7ec841c912f08f401d804b112e019c29d87b50f723f6441f90f71fbe4bcc22f845d18523a2c7508e9b0b2e093c44994d4a42f022c1de9216a627310461e880b1a3d485e90b94f282230ebc0a985650426022c0889313277a529e30986fb0e4e2c2601d808d216220f45848d231a2e34642a692f2961300ec04690b1107a1f0c7fe87c10f721ef47ec9225222e2c240eb80fd02ca0a2c0d4823d0a7643dc979841309d23a629ded08b1d514c4e2b282130116307490bd4a72779044690b94f1077a00ec04594f30aca084c3098727257e0ebc0a98111141e0304889812d02ca06141a480dd08f20f3c40d8823103e3f643dd883f1612345c68c93f525e52c260258b0900ce08f40eb828a82234c4ca7b803b0222383498d8e0a8223084c01d83bd026a3a64229811103ae0a2c11e90f71fb253e641d9378a9e7310461e8d1f1d3e3aa422981351016384c5078eb120024c6441d82011fb243daa78c565042630749dec21302a60ebc277808b0076310461e8d1f1d3e3af4025845310161d241e78479192a3afc9de828b03ae019c3dc8203907e4de2088c04b00ce1eec6498111022a080c41c53bd88a6310c1d78153047a093412790f721fe3f6406e883b055a11a4a6a853b0a8e06a40bb8eb0a42f084c2b2808b29e24ef430992bf0e4e117c0a9803b29e60304889812d02ca06141a480dd08f20f3c90b881aa9e7117c01d93130bd253cc87c94f79a3253d609a8cfaa9e70ef43e588310e920f3c32784db1d314ef622f803b077a310461e8d1f1d52202c2f48749277a20c2a78c5650426022c60e94a788be00ec6208c3d1a3e3a7c4058749079e11e432794a6a627385c09a8eac985f3464617880aa617117c25f816d261504460258c9300ce0444989544b8b16512aa77c47f1e9d53ae10f94eaa9db0e1431d54eb8bbe536aa74c4a5269d539e11c828ca9cb3f7c60f51e988b211948f454e3a7921752a6ac24d29a9538622c8468a6230ec498841498292444a2ecc6c70d861762a6dc03b29b5537e1d88292a9ab093c16b54d39fbe189c89354c78ed61b643558506a92b0a74a4a54c183ae48926a1c47f1a8552fe099811b860a4bbc007811aa97b1e4c8e654b587620a2aa58c4b31141526e1d8828ea9330ee489b548d827204cc71f4bb9977252cc5e053eba46252329dec4db079d4d564e68e9aa56f165c8b48b5f0c6a415c24e86870ebd4a0622e87a8925301641fd4893a43212641fe42898096445c64080fd03ae0694a5e8288848f012c494408b848e022c449524b8d8a18da449c21f11261eb2872c4bb09c9224ea4c865711254326083803f035e0ed414090c923d5022e10f808aa1c720ec41f90cf9fb21ee412f480b8f6e1f2c12f408b811602e487147ab88fe3522045c21f01151496735910b1ce113be14e829f06c511268588749011a0f3c0988479219d106623f8d188117091c20c808b1d46191476044198116196c12383cb21ca07bc2248e6d075e041c01f8153034a06bc03c90cf0042015c02a909701b247dc14e84190ab212440bc868305ad10662fa80890831112618b8107007e4e8c03c8021003e009402a84ef0c861eaa045c2470bea02241e590e503de4b8420c84490a4a054c04547aba98e3dda317c155219d022e01d862f0cb639b4380808b00763d3c02987ab079e206c41188250f8e1f540498f710266283c71f47ab80764fac71f833f82660cfa317c03b1cf2022c01d8f791ec613ce047845300a61ef4450890f104a48e2041c10701050cfe04987c5101652cc182823d24960cfa277c15501b2036c8f582bd05de) (ReplayFast.packedGroup 6 0x110c2a88c1c9ebb08aca6f4d5b8456526a6a1c64b0cc23b02666c12f0252050c1874c2f8e62053a60ec725295d1cbe291849c8e3b1c743974c11843e3a4a44bc21f112d2f4e24280c301b52ee6221907496571f2c3e687490f722a2689e83d090171ad4248868b0b09047e052811f1016022c01d8a891d51202e045803b09aa0554405411f814a047c045803b011e1f043dc881f07a216e45d28d1e95df198473c424788be091a184c173061204aa08fc11f15dd202e08380b9007e16a41e58c43187e3aa466692fb101606ba577c08b112f086c73a411f814a047c01d808b112e2a2698d8e9e912f02e408394f102a6041c01f85a907963074754880b8a7616a42a98557200a202c40f883f2625202e1e784791d7e036c36687cf151212a4577411f875e054c045803b023e02343de87c12162347c7ec87b9107a30bc74f411f8116047c68f81350116384c5078eb11d3e117401d83bd2002304441e90f704024c6208fc08b1d52054c052808b1a3e0ebc0458e9f0076047c1e78479192a198475f4801897a390a3d5c3d10aca184a39ec7250aae4f0a311c21b1a2106b615f81ac8a1b110c30993ff245e141226dcba5047a075c1f6425b843639b208fc04b1036208c40f8fd90f7620fc26d40a5807602947c1811f04b640bc286460f826a3f92286c50d121e225c01d8107007e114c27988a1263614ec05c8f5d0a9e150ca5380591f363e3c7cc807907721d44588450d9fd205549f78443020e18bc06e81eb055e4f7c953921484b7029401d902f023e029412d803b011e1f0440f850d08a64f4445085491aa914366a691311ee513be070915501b5096e08f80a51f06243c23c815527de110c9e5803b011e1ef4a6d92a929e63dec73693631c85047e08f80a50076096c81784ee89e34f2406f44ef83de323405c81ef007e041c03c8049274600ec047890f0f7a11e47ec942721ba44dc11e8fdf015a114ca77425b814a00ec8178f83023e02e440541ad857a096a08fc11f1f0602940d6890f0f5600ec474890f1c561ef43e087b9103e0f442b28ba505d2075c412808b09de0f2c20494cb29dd13be3508e2b0f7a3f6412e90f9298a17ac6d6823d03663f721f6c28b03460a320f3c28b032e0a320d6c11f1f06029427993d109e2079c01d808f0f82207c1e885650c26114c450853b216220f43de8fd9121e350c1f683b919b61e943d086d30da240dc31186110c1e08f413c8275015e13bc0b2813f035a14345dc81011001188e21a85eb0a1a04fca03460f8846386428681ed818204fc09641e789e2079c01d808f0f82207c1e88565121e114c450853b216220f43de8fd9077a350c1f683b919b6183c0f6860b0e7a1434060813f27ae532427780ed097208f43d482910c462f4c7dc473d8b2e118ca6386350da64eda307c3b90846183c595828e83cf13c401d808f0f82207c1e88565121e114c450853b03ce0fb438f87130772336c23c8d4303da182c13c8dad0a1a0304507813f299210ac267873d29624f9c8cc473d827e283c0608109030a3eec157812701c20a7c00b86910b2a0ff20f6d2bf21e61434060813f2991079e30784231a860fb41dc8b2b051638640f381ed0a1a030409f873c8a1b00ec98d850d04923562595c03b011e1ef47ec8453047a02bc0b2913b2636143601d8d03296634d2278c03b011e1f0440f83d10aca243c22988a127e60fb62a78d5a823f029401d902f02aa02947c194ad088600ec1e594db29ee39b4a5d87bd0f823f6440f83cf08f20fb40f381ed264e2cac13a8281023e141ca2d80fd11d22f145e49446823f52ec3de8fd5088610d425c861109e214340d58d0102ca047aa23c443007652b473694bb0f82207c1e7847927961ef442281550a02141c29d902128b603f487f818911d20e4c6a58d010e7e11740b694469657536c2218155257e184c280902128b64f7c0d08b2aa97700ec7158093026634021f6cc8d02aa52ec2ea85db081216542cb83ef07da53ec9068437086a46f2906c443242a141c38c920ca9f72f1487c8cc4a9ef3e0c0aa92a9014a110c4878479279653ce22988a1121e00eca5084b30a9e23a46b154ad8076023ca5693eea19307bc11587d89017055401f810703de01e401080d9053a18bc242848d088632349f7880b23da432427a8610a79713040aa93caa9e3054c1d781aea9b7110c91593490712536aa64c129025a05cca6454dba7de532618788790bde1842a63c59708c618e413a85d4a537113494d54bb82aa4aa422194b102120c1c95394c6a96303749e491cd27e708ac9b553f1886a141a993c15527de110c14192bf0c2614049ef819f01b93e0e052932727e2022c7c193f1011600ec229931b294222844878f971f4614ec25984b108f252ac05c810715124f7486f50d38aca434a279c03b09e54fc69f893f2a94f17a4a6d53f3807e243c0f7808b007611fc7ba808f08a61ef44508825094a02e49a793a31ebd4fc648781ef08f218be01f80b90c5d4f46487803b11d2114ca585327814a4c9c9dec08b1a3d4c9e01d8e2b11d24c9c487441d88a64bcc20e80aaa64f42c441e808b09664c4e9798e9e8e7b1cf488940a584360292917c13127a1485e0609193827e0362088c1111e31225e23f8f728893100c1fb40a5814a112444b8e72999b02e460e4897912e3a7260ec107007e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0e09a83bd25d21d0ca6f9208a09f117424a9181269d3fee059914c9fd746342504d5b85f61aa43cc86d898db0b7c15548618d7e156c4304c679cae088473446838cea1a0a5d7c68f0cfa12425c6cc6718da2e343ba8bae98db1dcc3c28b9498cf1e0c3c0876f172131362f68562988f48fc96c41119cf219840884c33898236d4839881897fb0f0c21e92c49797110c39292ca978304d40464adf8266088404948f3809623ca55ac6ab0db1045e55a8269156104563ee87f3213102be05782a10c8a311a057c0af0542196c62640af815e045441e8bfd15be319c636411585420a8c6458bfc815f0a846ad821f08a6045c3e5883d25e614ec08a87c50f7a1ebc7ea8c33015602bca5f8009009608f44a294991796366c5e04c338d1e0b240b2816d18661d448a385330b2e127a08ac453022e1f2c2f1821f21ae02440028001000e02ac0898115229e4bba645d0b108a6087c86b8091000e04c46454117a162435c00381169ab70a8432b8c36823b1f5c08e4363807e0d8a63fc0432012054461f4363853a0a8c083919285430d8c1508c16987f19f4347829d054612440704c2d800a3faa60fc23d15a3114c87b4acd807e1244568468d807e3fea1b1cc3f159a307c1b1868d2a0e4e6a346cc3f159a1a341b18c1f014a303c616821b121e198423c873d18990d8e0a983628d1b30fc56682a1183e1a3433e858518f316a40524363853e0a741d7822b06c531b661690011865319e266829f054654c2630c465209d307e5ee8bbb82a247fa566cc3f05422b34346867d058e0aec0f98bbb183e4d5c6308c670b0a104436d83d518d9319e6ad8c7898c300e4228864f116231fc63084430e4a155c93e8c67284f0554942527d807222c4630854308d249f4a4e53579776307c32993570822356c62353578cca194c333868f059230dc6268c470bd645a4231859724be127260fc2bb058e07cc346867d0812307c2c286db07aa30da968c5eb2589307e9ab82bb058e07cc60f948325a22f7407e9426a90700e43db87b50e9220941e890d325794d5e01c82bb058e07cc9ab87bd0f82209440f83d10aca175c2c592bd183d509e14e82a30086520a9abd52b011d210e4218898a517085ca534d5b88c617aca944acd807e2b3256fc14529f52b562f5844325892b460839426959b0a8433e868f053a0a8c08380d9284e05542484acb8166111c807496b896611a2466c44102824d5a344c29f054654ba20ec44125290a8661f804705420b1c164841d0d122f74603951f00be54d4a904689a3422f7220ecbbb07860b1c1648037083a54d402f896b087245f41099407183d10765dd829f053a30dc332841d180e307c8e8928b0426086c0989533181d107614f829d083a084ca95821b2a6e303a20ec665006e012c229829f054638ac47487bd216203f432586611fb220f46238c4d180e02b405585eb08c60ee411e8165083a18ec098875118663f948008bfd292e30b2150c0472a720a8405c953a854347f41e1829d054654ec8d08bdd054208f4344915f29ca1f2c33090b1189a0ee44668c0f043602440988ffa919b0a7c14e822b2a291a2614f868885430a7c4668249188e0a84344c08711aa2ff43308305189a3f8c60742a18bd61a3434482c7058a0a8414f829d054600cc8af85a50c7218dc232875f0772356c8958c0f00da2b54568831915bd233634682c705420a8c466803322be169456685b3159601b4558553b8cca301aa9cd1fd186d54d621f9534aa5b54b43fa5537875e054c1b155358af20ffc1ee5533875e0d8aa98c175025d54be0a18126aa5b1c9c118552b842e301a83ec83d107642c47ec907c92cb259441d5315807648240478131262954a616382c516d11fd621f85790c2109ce3fa82728827104c97e55278c1a161aa92c269119d548e0ae8536aa43199461b5179891645e28cdd19b0c6d5476042951caa3f02141e1804512d5547601e915eaa3708a46475519816a4022a8bc0470916509aa8ac72706c9544e12485e9043631f2a88c21b294d543e01c931aaa1b12b4234550b88d24a344e653d1887e0ffc9e8550988864802a83c21b181d54163838af4aa074984413481d903a44428afc2a105460f148af55019fb220ec979517982be45e2a7fc2db0632181c43d527f889a11a493f883aa9fb08bc3fe54fb898e4ec2a7bcfd52559508606d82f301c147862bb91e0861703041859420a9e71e943d086d30eaa0b5aa77c6b70d21537e3de86a108fa17943d454cb8c963552a63c64519e950562b29414a98b4234736532f8aee4cbaa5dc6451d0952c621f83c302c21cc4862848b221e1824a56c42b0a0d4e2e021938aa93719143258d64a7871c949e1546183ae1752a2dc3b128c130be2218c2ea88f15949e152a18a764a8296bc4c325ad501e94d808ea7cf42ec21e855109fe1e84241874d0d214f462bc83d8a487111c921538d877e12ec931d26313994c9e17581dc8a8b0f0c020896a8a3f115c3a08545092a147a989c6451e354a9e958883a8c3f187c1f24a87a6522a1a917c21f1b11485610d8e688d031b1c33a86810d86161c2ea4bd9843a046a5ebcbd917ae0b5a89bc3c9084210cc30b876d0c2941d6228844f1be53f3e3308e008c171c64395860b1f9d401610d8e729fd30ee42ab81ae9fbb00ec3a487aa9f0705849c64c1d8982) (ReplayFast.packedGroup 6 0x2e9432781d71eba3aea08dc20d1d06004c75c831108023a7474883bf0236475c25c8e9124a63f6441d8166862308347418311218a3a9a188c013041a3a0c02081b120c2092c7488e9d1d724a3c2a493a108d1092e230805907f24f4c03e4245a9be0242106ce9d021e364c0098eb9251e30d461c82451d4e0834a5f4245821e364c0098eb90c8a3adc260824b200a0584122424b821e364c0098eb90c8a3adc60e864f1d75091694781b1042640143988fdd25421412106c4bd0e85059e94784690a76152480a8ea682371f2c41394d2822b1ef47ec91490495043e0d8900e8133045441c40138362004c0988099201a364a04cc0991d4e130400981310362154c48280a11ce61cc475b820d202a3a0a050c133297d0266009809929be364a04cc13103624032009ce9d0026364c04283111cc211940d88c3b186e026475b85eb248608b400e90f301424b2c96886e908761abc935815d0e6d02660098d930622398423285f50cb63aec8048ea7021e15547538b170452152404281b111e22a7408d86e901321ac44c68ae708fe3a0a08dc085036223c454e86e902ba1cea087cb170a9208a473987070aaa2bd2009c10f1d6e3a7432d833f1c22046c75384bd0622043c75b85fd0f7a1f143d7928f186a30e410f85e3223a446c3d48305002622ec4648e7324ae0d541ad824511b623440b382db2031046e1888e61021e3adc74e85fd0f7a3f543e287af067e3844232821f0cb63aec3a885511d92059408d93111ce517f68658eb687a700dc8588bc0867f043c75b8e9d0cb621f475d420d8622022c730410f88ca06c42f5820d0c2215940878e11010e13348ec92091d05043e1888e610bd606c41068617045639cc232810f060a0cfc46a93bf267d0cfe2f581b1041a18441e98465187630dc19f85fd1d4e4b445fe9335173917f60d880910f82207c9a1913908750cfe1888e610bd606c430b822b1ce60c1408786110cee1aa435b831315b62b3c56e83310eee2b4c1dc8eba841b0f4c1888e610df617f41158e730c320834395871f0d4e3a9c75d80910f7a0cfc7089021060a1f1c3c08ada867f17ac23281b1099a43c49e38e90841b17f41888e61045639cc30c85eb08ca06c461d8c37041a38442668ff10c162e747538713067d08362fe83111cc208ac739861907a617ac23281b1021e0c1481088d725a21ba439b8751012218ec3de823d0419186604390b911aa0c14708433f862239842fe822b1ce61bec1e985eb08ca4a3c0d884d5205a1cdc048863b0c6a1a143de823d049a09d47ec85a5015a0f140008ff1067e38422fec6fb07a617ac23281b1187630dc87988c711962a3c357843b1fe24b44374926b1c223a9c39b8ebb0f8e0d643c28abe87a717ac0d88c3b186e084c87992cb0df61abc1e98ebb200a1cc438d8ea7173a3fc4a4b8e1087a71c9c802431188ca06c461d8c3706223a9c456901b1b260f4ca6f88b920a24ba470884bd0bfa17ac8ec92690f3e0244109861924d61beca4b8eba8f3f17ac0d887c31ffa467a2fec3111d4e4ba470884bd115a406c6c994df20a22a6445d825d251e3adc1128091151e4b343de87c3047614ec3d48ffd09d61bec2fe86ff153e3aec35a8751076606bc2c4879ea5d30c44753901b1b26537c1e983c3115a09740d894a6a0a30c44753901b1b26537c974881b20a252faa6fc135297f283c70852e987a60f0c80d8d93115a09740d892e91c22529e7f885eb046a085c54752e9915a22e423c83d306223a9c80d8d9308ca06c482887bd01222f0411280351d6e0f842f5913923b141461888ea7097a22b445d88b907a60f0c232928f036230ec61b87a90bba10ec82892692325414623c81b121090f4e1888ea72036364c9478e83077a00ec5078e11097a04d497487bd0f821f0c3d4881f1ffa11fc2ee81b107a613ac2b286fb0bfa184475b501b915a0c44753928f0362480c8a68d1d1d06012c89889dd103522b60d890511159263680d898d07c1525e2a587c6a24715548915139987630dc2b2926922723a0a828c08920a212e4098825d042e02443de9497294e054c11854a7a0a20c4461b8c3b036249ac26584352596185435781530e6d49ae26484cb086a11943a892cb0c2a18d438f926aa92f4a3c75b82350bc623243d4505188ca04c49a19497294e364c8288e9ca94f06c412e80850282055c21d8e111ce617ac37a8305042a08cc55e505186223a9c2329343036209749478089042e02443de8fd9294e153475d888102ca4142a53c8ed158a10ec2f58234a92f155475d86671d394d0e1e283c312bf101c47148ada01e364a188c8ad0982097423281b1187630dc1888159268624143058eb704661ca4a414311915a130412e84650362364c10b94971ce608c4465843b25a217cc75b865d1d76220443e831112be3842a4bc1b102b6241439887291d6e520e32e8eba915b09740428d93042e231c11a88ad046142268448bfc962f4a3c0d88b17013e3a0c01a88b0a327464c74e53578e4e4b2a947c4531d39464e32f8eb6a2c34b648b0894c909f04d488847c7826a12f4a028847109e3f543e38bc101220004001812123263a7293ec2171cc1464e7ec845303fe02b28c6c03701254606221928e8ac307342b085a4a29f00fc06d8103245a483284cc48b0c5d3fbe04380c11fde00ca839c1511ff5)) (q (ReplayFast.packedGroup 6 0x25de4bb8267133d225e44b8d86a3870164200804122ee01f480f93d31251182e020860a988f10fc62351b98082100402c807ea367076c009474388861d0a89bc3c3226d467e32f9416a327197ca0c4f098cbe3c22107c087041d462e1df91d6a173154c85c48cd816623328b5c0c1249131b63528c6ca2c31324911487f82f221fa8adc2eb238503ce079922c99870a8466140e788b2039a5b4c46316d1455e0b093a4a26b119489a514f810e489a304c3c30c1144e621a9250a20b08648824a898f72207c544511d90764cc2102c16d097e150c8274121811a024425e800310620814090511ba5364442878c4c7008e122c9a490150312424a865c04b04924cda85cc4c125b9423e41294e8a0db17f40ba8141099a107c90e92e4a0a31444738504980a61d4423290418c7618d411e858b2371099601c904108a611a402582650f961f343a487b926ee0f3a820c04b08a6210a3cfc4530f3d406e22a804d115b150c4565019803647aa802c0592505400e858927087271d641d28392932326442734fef8f7a1f04412881f224e16ac1e84fd3a5b23fb420f915a8ae315c48f04ebb808a54d275cc59d18993ade39293ff0e853abe1ff8fb49d4f46cc41d4e9d90ba005ca9a4e918d161602741d05704a139ce31a9057215d39868a494430f95384611d8b6e9b77011ca9a4d93885a184268ed0030daa421261dc45f24b923a601b821f11d130e610f94d8986f2d7c8c84c358dfe1c1c73c4c1d844a3a4a00dc01b22d52ed655a80de9727041c0a981a4962f085c0494add897a14f40b6904e959f054c11d4a9fa316491253ac38d267925563c18954931b1dbc3ba8769172509661c6825892ab1dfc5da48db85921a3c24e48d180a636ea45dc8bb1b2523261128e569177159c6ca47c7807e4072139c23f04e6226219fc48b14e9081e3e0881f2265004e0098e9c8363131c0a58500802706c46c980130f8e3adc19f8e8302a214dc114906c80271f1c75b80131d5e081c7539001107a212419f8e830976150c739870709d213940988139026e11e46c991571c211f1e0098eaf040e3a9c800883b1fb20cfc741928f0362364c0a88537045a39843e3893b1a391f1e19f8ffb1d0506c60098eaf251e1f1c1038ea70362004c7579001107a42c404681391ce62f04708808f026220fc3dc883b1fb20cfc741928f186a30e499080c1008e0f0c2008059020e469c84b8fef00fd06c60098eaf040e3a9c800883b104a20f4424833f1d0606c461d8c3700021f5474888bb1192364c01b8d1d25b225342be857508f2121c3489165026a04e47088e730617134418548c990763f6419f8e83251e054429b822d1132398245dc00700263abc1038ea7097620f494793168c174b642008059250e458219fc2071d4e4a3c0d8833f1161081e45d8e83077a004c757860b1c2212fc947854308d220f4418883b1fb21f5c0b691f9015600241038122917722ec46480531d21232645d92350096347245dc0131d5e182c7088543251e05b4a8080aa917342ec90648ada8de11a2305c4c7010e004c757928f0362182c75b865f0c8a398475c88ad1a3a1e7c74890f10be24584741811f1b2602d49c348ad8c163adc32d8ebb0c8a3ae40098eaf0a864a3c0308469115a20f4231874900c222b41e284c7010e06c4060814b2492489c394940f08f2122c9bd8e828c17131c04380131d5e150c94781b10c16347445692011d72193c3298ebb1cc222e4741803908d220f43a491dd29b522e639281b10916503a456cd1d00263abc2a1928f2a163a4230cc82926a5182e263808700263abc94781b10c16364c30c8e610ca63ae490087c78f3e3a4230cd28f00263abc30c879f8a8611a4946910a8e871c948fa46199d22029491a8e828c1706c42fec14124050c463f785370c1a141a122c7ef0c2211e48f340a1815a216c28c401381423984009824501723472122c0a11cc2004c03080b71a3a012c1228ea701424a3c61a8c391b2600dca6f808d244a1ef43e08fd90f7243dc0559041222d09161228d93014239840528e830362122c9e542458142398405b80128237119431c410f844a08fca4540a1a3263a7405090b1107a4a3c23480a1216220f494781b10a924de47538ebb0e4a509a050c0a1021e364c01b8d1d06223a9c1228013017249f2087c10f014200d40d881510145043e1888ea7042609146c9822d1cc208bc73980a100060004947810f02363842188c0a1002630ec61b84c10622084c2fe8e830c16364c01b8d1d09164314887923500e615d49cc914e8c1717f474183c30362021411692d11d3a39843298eb88bfb06c419fc03b0072364c8b38d1c862302840b38e830076323c6c9416789824122050c1671d4e02841888d9282c708bc0b1431182be0cfc3928310867f06c49428311991e3aec74e822d211d02860b38ea7011a04c40d880a1120a1cc4739416782ce364ca6f808c82cf06c40b38157041b08bc9024167821e384400980b31a3a012c05b8e61251e06c4739804302a2028c109823f11320c1408d87cb001e4eba08dc8991fa64ab2087c0130166347402580b71cc24a3c0d884cd02ea050409492e5005e2554181921304263ae444c8fd125c5004e74e810f1b26046c68e80131d7200dc3228eb70bd24a3c61a8c39049243e408a8c7d0f9a471480287b91cc2) (q (ReplayFast.packedGroup 6 0x72e288851515e101ae17981cb292901a610d94b2809f01a4210842705e60e9402781cb2385013e4e0804f07aa0bcc03583b9239a0e9414e9277055e19d4a4a921903a60a321eac2f3055e1ab433a8069084e108481382f324ee013c4e08107074a470ca4a81cd0baa10420e5c675055d013e4e0804f03960ffc00941cb9686033c034841f033a061c2138423084a476421e914d0342072c206853107721ce411c895d07a91036179849f0cf60aba1eacb371682225c5994069877201a219ec05d08c65112034c3a500d10a067a480a51bf501a60e580cf2792322419e89c100d20f540c382f3055e19ec33a80d524ee421406580d10502013ca4a81a1020e10349dd92ef1f76063c20890bd0ba9103658d85331bea02947a1406985e60abc33b867501aa49dc84293c913820a741c283f10eba01a47dc90fa87ab1ddc2dd433d833a4f2406781cb15410a362ea840c8503403414280d10145072e36082810262072c0ce8a3083970f54140833d1382013c1d2819d01a2032c08392d103963244601813317ed072e17994952386072c1464a3181a2026a1eaca3105e649dc1ea4a3185e60a741578675074a3ee21ead4e305020f540ce828c850304c44e080d505e60a1414081a1074a49dc5728a310a06443c034810727ba323451d4ae5874a2704179914d055e4f24083867500d228ee2048ce1292928c617992771686013c4e083a5030e0ee45188281067a041c8e68a3b167e2b9409b8bf515da379a572c2f31afa2b945eb4b3f9382013c5f28db715db5254572c5d5167a166c532c3c3081128ee5a181871462041c10980fd147604e409a88d919fd28ee5a181871462041c10980fd147604cc46c8d029477236469a4a3182621fe24a1d3df0a051b060988b4314750cf617993df084e04c419e819d146210e413b82f324ee18445b1433d886e109c04281311382013c12e8b4301aa2994283833d0342250c78a8db3014a041c3608f0e94cb0bcc9ef4a5b958e0c9c56d4a4d88be177c61c4a3b830e1fe2513c42527e128062ed80129383455435b86ad0cea013c14e83a500263ee42ed4987883e0fe24a8caf715da145c5544767a3e639d233cc6c30d8a1e6a2ddcb450ede2d1a19ec33d13822804193895087e31b141c2949487ab0e0436381d129290a1e2b285b716c901a60838410809f0bcc93b93c907aa2cfc1ea80d5191201a421380cf086e141c1799277009e10e421782af0cee4f245a1827b050218e414381a1077216ac3ae8a65031e39e44ae833d17590a1e14385a9202e01dc1f843d580d20bcc93b804f087210bc15786790cf64f242d4829d07aa09ec7e494ed1f7d0f5606a81a1130e16ec52d8a3b144e12949778a4c80d30bcc1578679279249dc2d48b6700d20f520fcc7671cf101a617982af0cf24f2493b85a9050e07e4034807707e22e842d88b9e87e316ac572406985e607e403485a5078a2eca1eacb3f0b4a0f141ea83f1176748dc8134b6781a2033c17992772792032c14e8b4319120abc33a8b67217a2cfc59ec1cd16792d9e1658b671f923d9c1e183c50b52103451185ab14492d9e59f81d1086610843088b63050a028c5b285b713f626e453988978652225a5b2c9990b7229ba5b1d00d29cd2d0e179837f270e0aba59fcb6316ce2d945d94b3d83a6409a590c4e309c22b9a58ec37f061d2c6e58d8b1d167a145c5a14b1d8a2a144459f4b1b963a2c6c2878b20a73300dc437538d8196034406a90272772239c9dd84a511d54e1e33b830e9547137c54e84dd1531137e5518ae909be2bd29bbd3771dae191476653778cbe4d4e3238f30a5df0fbc24f51c385e60a7416b81c70386409e0689026a17b071c9774259838a0962835d06b23ca1f5280cc16d25251f1e946934e8103041c3e3401b8102006c85e90188497092c8e14de5897a3794a02533f8a961bfca02533d846614da8ebc16d23ad4c8610f886ea3eb04d48fa52db88b24d3c8248493086a36d242ac48b25b5147e28f94cf10a947c601c91f11c554106029845920814c5e229881b103e3f64412883f24ca4d3c2888468a62311348248aee9917030464552ef838600ca3adc6950b6e1aea377c6ef0eb5104e23f84131161479e22184c10e4a4604282847923cd4ba61de9230a5cb001497752e38c8a34e295cc4252571491e34c8bab248e221a968c3c507861032956ce69060a381a950c48f0fdd48ce2af81b896ff2dfc18c8b8e8a47148c919468b8d161a1426944ed88fe212c276528f8bc64a1622a938ca50719dc3428586a4fb1a2c33c8490a4bb405c148525196220a425b2c5b316c92d8e2de85b10b6e2d8a924c5c7207119ae312866a87e718747e040f98f9e00cc1f980f9094119ae1f5866b248b21dc453420d82ba0832916c997061e0304268914ea44f0b2c15e81f2a44712ec22e804b22092dae01c8b6aa4430f0c9349220a43b49a495f51f580762f0440bd0772162205c8fa520582ca14ec93f51f5907a53828f3c13120ed47862f5846523b1477625e813508f221062a484e71ffa210497951d78a864a4a5fec42b0c112c4e83f8bfc933f20d444ac435278d205e84787bc841b111c10647118efe0c7c1cc881706bd05ae44a816a8e1f0bc49ef43a18e1e19b4388439d8d7e0b8c0df8b1285630e84158839c92f70e648268baa92ef25dc136826312f5) (ReplayFast.packedGroup 6 0x22622b6c56d0cde15ba1b5c5670025061e1b581871b29081e01d820726e530e626286e90a0d30b624581832961304e95189f8981f155c7f04bf797ee1d0a21bc43d129a120c24492d900b21004020842b086e13145f2915f250e1a42601c3b322452fde99792a897eb42c441e9332801b3f642ef87a9001a3fd25f3d0bb28152f9636486c707e92f5e96b938287f348fc30843d98cbe0a82011c43d0986131487383d9091210ac21a90bb0b2a158c01183f89767084c7ee4bada72e02aa5d0d0bb090641fc96f46778e6219da5cfd26923c12e5e21084330c292e1e5b28616970b1ac42484b6b8e261c7c5ce4b678866108430b4b658e361cb45ce4b6389761bfc9034b578dd23b125a7c03b0e622fec3088213205d2d2e0de8267264d18b60e0862d0d9d2d1e25d845b1ae52d0e18a836689d313049ea41b5909220c40da84e8966708b43fe4525816e39b420e8e69077a2cfc737815123fe149473a8d112262206c2f18b331c0a12f422987a89667283c73884bb2501149673684530c3639d401e841d1cd20ef459f8e6f1826303c08392fb035e006c5a188271666196c0098e79080615542924b438bc6498498c84bd1ce2283c7024b4188a64c6c9878001252d2cfe2229294962b013403385b325792256232881b112a2c52513c1ef0172435451347798bbe114c10f824918fa0014000877924ad2a2687c87cd006e012c544451d8a3a08f439f863a967b0164201807e849701041254b338cca195c72a861b1ce92c861bc8dac9293012c2298039129114a6239852909a52c6e17b81c503e5047608e87ca962b206c40f8835107e14eca704afb9fba20f257bc55123cd03e6042803d01f12bb601c8aec95e7012c5b54aeda2b22e9202ec05d0b3e0fe2574c65310be4af2573c56523552b960258ba50f923fd256dc54910dd2b662f58c2a94ab013452a806695af085c61691c48bff12f409a8549077e11a441e90b1109220c404885ff28092b3601d8135097a4bf2068c43f008e01ac8b080d0958f085c4374aad951a09c454a4aab870a42ba07ac38d01e90c0635583009553010485e8b1486a71e2c1a983ba85ab0a7406582d105aa43fa553c3530f2a0eea3fdc8650ff50d361a6927490af1bbc82986168c3f07bc9d1441b883614f498f4415892a106c20a85430c3e188642b86208c3f125420a882b0c3d289e513805700aa519a513c07b00fa07a408640af980e28ec4e08c9b144e02bc5f34aa58772448a551c2a119352a8627b8490953313d42484a3b9462301c0458bdd144f301c05b8a2694630a84612468f938219f434782a302aa2b32513c9c118fd27c625d853f231127be37d8f0c9383301c4a1c943015e30924a8d18b104d250e20e8bdc91f73f6441d900081071014041440d80961032472c98d12aa2e5a44bc65b1ccd1f867638e2a8d1b0d840d742a3853a0a8c34647b3853e0a741d983668ef33f4499b476182ae4532206cfd9266d0f9e2a78e6686f3217400b83ff22d210942f983db07ba11bc873435186f203943d9428d8096114c3db8827107a445ca8683e681a315f491040cb833a013e027834f06a228c402783af01a20684146834f06a20d4c06a80ca838f086410f8d9c8197032c20681c68ebb1be45ce4677944e2fea2dac1ff15b5138e2c2876107b510366c782171cb90dde32f8e5c86d70864812428d8d5a013c17983b30db1071e5628ac709622b0a0c3c2172049060e21384370a0d03460d0804f06a20d4c06a850281970a34551406b887e0f82027c06b0342067402780d50386071c06880cb2792060c01993b911f612c4472418380564e32027c2f327be013a0b5c8cf04ce231209ec4b111f9013e9e4816b009e06745a18adb033a06845a184b115b1013e0b582f3009e01ac16581a10cee0eec3b28187033a060c271869d06560dac44e87e1027a044c2068aa8830706740d08af502d606743ae416b833a0354574819303420354281819d15ce19dc0c9818716860354270816b169e2e1c089832b0ff238c20b5c67709c20bcc027806b05960eec3b2818716860354349816b030616d41bb832b1caa076c0838d3486ef03544f889ef167a2e120c1c19d0eca13843498183110e216456b836b86560daa0b5cb4b16ae0ddc089832b0dc605ac1b54677a79206740c981a101aa19dc54e46c1927e2504019437b8c520dea33bc67715311a1e30092450cd1063e72a82191ce901ae0c780d500d606840ce8193153247349a8467789622a8204dc233013501ae14e806b059e25c20c7c1a1031d16ee22386108a67107ca5644df884e10dc28043f18016454a1d4ca691ce90a360988b2109bd07e66818cef026634d20e5ce55027204dc6b8418f96860fc40358383033a0ea414691cd020e04c43fc80d50396063c29993bb0cee07e42dd86c10ef240fc34386e908c2127a3bccae90ebb12c457d46c18d820cac56b84b115b51b062708e791c621de40898ada83f319dc8e68ad915e62bdc3608535099640fc57a832b03f11b0606a82f308c249dc842840915c119de20f84230a69072e09887f9039639c41ea92f90e72257456c832b15e9072e0e58fbb0cf61a1c39b867715b22b9c5548af50226138c1958e308cef16ec28a8afd09622baa2ddcaa5081b12c455541cb92a2072c556850f154d0f566bd8e70851b04c406a82f31285)))) (q (q (ReplayFast.packedGroup 6 0x13c21984210dae185c99392ef282e0b2c0fa93eca82f2e1c00e802f0ade066c9d7540f826a28faa05c1a311894fb61c0823f12f90afe1e483c52072169415f93ed1336013c36b93f18eee26629f6c58b274a2e1c1e18ed31942328c0278b6527e23c441cb93eca7e30f241e286c70b4a2d94805c2bf20154fb61e483c5142640e44c153d58a42126a9deca790b6e29aa786c433079210a41e28f0ca75f068406c53a5809e2e1c1e186630cc23b329d1c2ff0dad4e5e362938d8dce2e729c3c3c3078a01d42054c6798ce36223bdc77b13914db63c08a14970f2e1c9b680128daf10cc210905b0dae1aa4308536d809e19849a8c3c31cf932762198421079200ac2148fc70dce411a5c3c25d193a42fc0578b86a17f0f0c60d4c9d809e10cc1e18429217e32745d3864f195942fe1e18e7d217e013c9a8822d26d9186630c9126a6db0f0c6c4535184ba02bc21984210c2e0f1c30a905f0dce0f0c00e84290c9e487c31d820b0b7e4c0c13f809f1b11487e1e18e86a17f42fc1e18e68a17f0f0c12e80af086610842d4804f078a39f460c8c151cf6487c30b82132686344c85f80b9120542fe1e1825d0b52306460a83c51cf6084c02793431a261c0c73f8155217d4d0e01b8e2b2162039a90fc43308420f0c1e4802b08521bec7e38e7f02724d0c2a6843307860f1473d8431085200bc04887bd0f863f647fe8fdf24ca5014327823d02ca381c743921f0c754d0e1e19214a64f4c9c52e877714c54c9e3be878114fd4c7e4e2876f137d4c0e9818a838eea1e0c541530394321dbc50a52efa5de285c3bb8a14a5df1e0c3bf8a7ea5bf1e0c52e47478e8e37ea96bc45900094b4651484ab14394a8e48a84b714514a5e1e383c511fa12dc25588b726b223aa943c5b10b662662940c6a90b0949d60e485a6a17b23e43128906a15342a44f5893d217a0c8c38789d8a4af276419289eaa48b264c2de8a6e8643481c4d5832113b1481e18d831913450ca68c189a313ca0ca44eb5183a306269c19c8a02a3070c8419289c2a253285448984af1415275636382cf05a61b144ea4d2384da26aa496c8d30632235a42fd3c71075013e4968e67009e199475147478cca378a027c7471b32481c7519129125a399c027843308420074214802f0166460c029885f1a4600e44a483d10aca3b0487993c7012e1ed4838485f809e02cc751892d1cce217c32f8d6a90bf460c9038ea3225224b47338433085200e442f8ba50f6a197c9e38fb290bf00e44a483cf07a21a84029845303b2197c42f92bd105a1f4444c5129925a399c3298ea286a306f41a887e303b924b63a3804f016e36623a3c3c51d2e3a8c02787470172481c052811f007610cc214864b125a44a46b693c7103616e41e851298b5247441099136925b0f0c1e2804f0e8e02e490380a50b52102c21983c90852261481c827d144a18e42d58aed1ad91d1e8c18e67240e24b401d83cf121e206c1318746925b481c8c18ea3102e04c4496801d005e44a240bc81725cd24b6044892d009d460e1e28e96809f0f0c7448421201e36648c19245009e399c1e192570502192c7605257a306013c733811f23ce10a421983c90786007401283c527b640e492b4b87886610841158b86a307013c733801d004a15ac0f79182a4af18e413a9136a48b0f141e1924512bf16a44af5245a442378c02780a51ccd4886210900e809f1084807804f1b3104161e183c500c20412027c04f0ad70f0c1e281058812238a027cea32686238c21984210ad6013c47e85cb060e184432f8ebe809f238c9a192070ad601dc46283c7078a4d6447581050b524884110826b100a237402788d2a443129c487456b91c616a400e802500f222dc2e785d10b9223d447e88f90cbe156c34a82ed0d762234432856aa40f0f0c74451f3878a0f0c20351e78786500a7d8c6650ca63ec28f0cf870c9a3e328e2ca1713ca0c6450151c3943e1294259915f943a4eec48a5159895a12ac4914a3d946628f48aac3c7078a12dc255891726b228ba09ec13d277143ee87d8a4f0952248a87dc4a7096a246285fc025003a2744017810723d542f649e89eb0656285a857c769142d112602c8448a14b196c3278f0aa0a7021c2639508a09b154c86f502f89fe035c282502581ba522406c484d8cce37ea2a0c4bb0a82213280bc6611ccd403625e91889fc30744811863496ef119431a4b758e920a325b8cb7716ea1dbc5b84fd1847e3b5a787ce790442399a5bbc7730f022dda5b6cb5104e22db2786c2cb0b4a415a763cb9f087e0f722d1c2cb0ea6168a762c45d09764412718c3ff22d120e69de8ce68d9f0ef441c42b58ab621b441b82b50d9d381637386a70f0e1cd26bdc77d1af536de1ca8271022d2c6e376873a93a30af415f82bb05860b04981477b93a21dec4e74833a6da20ca13dc27b16351fee15487fb1f7936ce3fb82aa9af713741d0472f8efe09c41cc438981ee1cba1a6c60d217d04960928389069934d61ae870e803700fc00d4d038b6e2012670c371073132462de88048eb70b9c1cf904d0eb531fe0df81e08db3009c00c80d885bf0b7c9f642b985f61b62072c0e5057119be017801d01b115be177834f0775074631a81d10c75158621f83da891b15842d283c90065082e2f58634821f121424690a4800b089411f810f0bc60014000820b1fa2) (ReplayFast.packedGroup 6 0x1e1496f477b8ee628623afc3c7078a4f5236bc77f009d1a8e35b85868c8721a432185ae86bb1aac248435187920f0c3548586860f0ba41a841c7838e1f6c76a42f9809e007401780d901c20684180932685b348bc742417f809e0f0c0bf865b1cf905fe0bf82aa857f00740178bb4857318044dc42b38842007415942ab87863a12143c2872489095e1e1858282ff0f0c9d2817f06ba013c3338f2c832b0f0c00e8025078a4f6ca01417f832a10cc210817f0c2215dc15c8433084205fc3088577032a0aac0279327057e0abc0d08256857f10cc210861706aa0d3c0279327003a00bc9d742ab832a0be41778257809e4c9c00e802f193905fe155825702fd0ace0518197013d05fe0ca835d02fe013c13689bf11961e040d189b484af0aac0bf819506ba2e1c17d826d04ce268412b945c855706549ee8b87032a0d5c805817f03ae18349d285f5009e0f2421483c50baa0acc2d3927b070251742b782d9057e0aac53b876f14dd0aae351856d10ce1ec415542bf93c61dbc4f342b382fe075c3068c8d032a0d5c5c3843308420f2400e802b085200bc1c286e70ade0eec15d82f91f8e45fc06f419586ba06540bf81d7009e0f0c15986d7057e0c1c98186c525de099c3288b650c1a2724a3f8ca8860f1b0c15985f5078638b40ca82bf009e10cc21083070c210afe15993a5009e0f0c6518ca116ca0afc97746d786ba0654691817e85670d740ca83c3056626ac10a8e6885672e1c15982308ad3018420442b386ba06540bf804f086610841e483c304ce272446e80970566184497786a9060e1612159c431078600bc31e920f255a27aa0f1ce6d060a38ca0efc1e30566077a1aec3c3170e395a183ca070b964bba0cad3a5170e013c1e18395032a0c1c769835d032a1b5a1aed2ef0b961dfc515430784e205fa15fc43308420f241e192810c21094e00e802f01bd06560bf8b87009e0f0c15f8195053a1acc1298307173a1b9c541430798a20e5c6434253853a0e540eb83c308520d745b286c7059e0b4c3628c51041609ac12990aa832b0afc0278195072a17d41e18aa316ca1b1498142578786305c60d8b64832b05fc5c3804f0786095c0ca82711d85065615f8b87009e10cc21083c9078600ac214839718a23f1c1e18ecf078e152c5c2801d078e00bc1e280df01c24d640ca8a5d147a0b2e2538a4484af313c1cb8c8482ff095c0bf82bf8d4e1b0c219842107920f0c00e83c7005610a4017876b239a0c1c15d8fc7285505fe3af825702fe0afc9d285f5009e10cc21083c9078a1dec1658fc30c2a175431e8d350f0629bc53c89ff13c6156c16d83190d4615a2165c04f05964c0a3bdc2cb009e4c0c12b82bf0bea0f0c1e386c50dce2a8c82f475f8596260c12b804f0ebe24d4981475f8596095c4c1817f009e0e3c964875f126a28523afc3c3078e1e0450685211416129c50483598d622a6212bc2cb057e013c4e382cb1e1a013a0bfc2cb009e05fc4c1875f009e2e1c165817f1306095c361897d07861a9c3ba8269133a313c9c6425793061e0c4cc417f85960afc027817f06b2272412b895b0ef5095e027877513a61b14219842916ca0b1412b86390f06171c4e7435982fe0b2c5c3804f08660f0c21483591fa24c0c3618b650c76313c1208ca89fa317d41e186c51c5b2a8c5b24359857e2e1c1e183590e1d05fe16582bf009e05fc4e3d2ef12b710cc21085cd0c211c3e1248fd082ff013c165817f053e40dc43c86ed059e2e74353930282ff013c5c382bf0596416c210801d0e1e256c04f817f0145256e5c3804f086610841e483c3005610a4306895b21520e5c6278c511f8e3b3c3c2843108420f0c0179221012e0634a64894b026e386a4adc04f07863b0c3338e6c926b0bfc3b5470f8e1e10c41e1802f025e42fc8c78ec31c5a08fc4e3895b022624d404b88cea31f10a40178431025e10cc1e190a9072e463c70d85c7060a18e44fe89c70c4e3f428c7c3c3072e386c182878313fd42fe1e190bf1cd20c844f5832d13ad42fe1e189a1134e0c8411f8ec2a0b70f0c1188c6720b626ac3c189be8daf10cc210861085970afc36b82cb170e013c1e18e5720b20d643288e86a0b30e0482c43598866108421486390b861842165c6d705ee0afc5c382cb07760d6439883c3003a42fc61f8b64a0b710cc21085cd0c2932760cd80d885970b141678b65009e2e1c17b82cb070a327421081f322ce08c264ec433084218542e6931f08420f0c00e81f3231e319a36bcc9d133a1b5c027876f27ba266264ecc9d0dae2e1c1e186c5070a0eec60b8b64993b1b5c15f804f0786007401283c505860aec17d82f916ca26643b78781133a263c64e81a30bb601e420446d78dae013a788c4af12191b5e4cd877d2816263a15fc04f0dae0afc78882fb05ee4fc44cd4f11809e4bbc9d18f0d93061d7e3bf899a857f1b5c15f93a5170e0f0c7698ca11946013c2198421079200740158429005e3f1c5b28f11072e19447a386350dce40fc8bf875f13060bf406f475f803a00bc17c80de8ad315a443387b105511b5e15f86d7009e4e945c383c31da632846518b651e220e5c2148421079210cc0158fc720b64fb450a865126061e047a386e7141a3c343af917f0a4228242538a0aa7db4e941e18b871da6013c219842928ba18e43288f468daf4e945c383c31da6)) (q (ReplayFast.packedGroup 6 0x171446288d311ea078447c82dd0d3e1fea03dd0390bcd01de03d8077037a416203dc07b120621d407d81e082bb0f241e186a280f701dc48182b300f610cc210815d0c2203ec43642d587920f1c14e94ee82bb06f4210801d170e06f416a8421003a08d40ae809c868726ac19889a285ab06f411982d485ef2a9c92b42d58842007404f827b92be232a03dc077038a06f417b81f50b5209ec1c0890305661d942198421003a009450a86110c2e256c2e788fd00f60b544698a2f062e0d0c92386e311ad28be00e802500f6303c1184a15838a0bdc0fa827b084200740128a15013a303c098807b0dba174494b4a15846a2e124afca9f1b29248e36186c50f3921d648182b300ee21b60e281bd0f3a0e3c128474f94de247c2578a488bcf4ef42e6c5ab0b6229ba1eac6e5073f179c5d541a18a2e0f5203bc429086601dc31d85a51206241c46788f905661da449888a510da222413088f501f61e743cd88fd0d2616c435d82ed034222da07dc5cd142901de03b838503ba1d541cf878d120603ec46e439f8d8a01dc16283c9078e0e140ee874f0d221d4c481839f119d01de48182b300ee1e443c78bb48b4b0f241e2927481f7233c134837105661d9421983c908520f1447e869305ce03ec31c81c90b4a16a42e485c30d7621d45b240fb85ce1a4c1598765232e235c18f8711073223d440993d3111223e42d886ba80ef06f41e188cf11ba09a44578903056603ec03b88e2873f237413482b3037a10c42108031003a009401787a527720afc35588f909fe239c31384dd1df103ee46788dd04d20dc41598429004a06f42198431084200c400e802f01f61e949dc82bf0c7223e48cb862711ae3bbc780831f0a7e39543528ef881f70acc3b283c3078a1e3447e869305ce0e7c409888912be1aea03bc6c50786009401783c5080e102449181f100ee149c29080fa93cf07242e485a492470f0c1e287a50ba2101a48dca3d123612d42598a5c9237246c4f38922923328bc48c8c33122d28be5178c33095a28ca517ca45096628ba25bcca9095712ac6278a45096e293a255c91b124612ac48c4ca988620f1c21483c50936127c07b8534993b460c4d14c51878e0f1407b84a2989f12bc2568a5c986712a4252891a981f108400e819301392ed6018801d004a00bc5394b87813e2e160c388ca94e74a5c9dc41dd83ba0acc50b44f7856613dc54242b9856e0ae44e142b78c0a180c53941bd837a0adc0f7856a96cb16a4159876507920f1447a85d30c02169c30e8668856f0f141e481bd207223e415b85b10b5623f450a88f4856f06f41e283c92072240c21984210786007415b82751196027c30b86051e8a02946fb42b791f210cc1e1801d0852233c31c86271e8e02946fc92430b063eb40f0c60111e906f612e88c512062e14082c8fd22b616f444280a7037a04140f041bd85661d941e483c5056e06f40df8b65119e23e44838fc10c3a4b525c2c25d032a077e2b585a9118a0074012806100fa172c2e288f511f21a6c30092bb03bd2d961e483c5037a06fc4678fc311f12d2e1598765145227b44ed83251009078617581e0956b189c53e4aa786620c7c4eb49ff85c62a9c4098a99156a27fc0f0c1e12086456a54cc2e315312ad617182b7037e1cbc18f89fc954f22243f3915b03c206fc53c4a9986de0c7c39746878b520acc3b283c9078a3f042df861d14461a1c1f54a8386de0c7c1cc4a67a06e1e7250ac3c907864a02501c2a325f516be16485ae8ef714ec3bd49e7896245524e9c6672149273e10a94848d4b056c60742a98d4a0aa24e4c5bd16950d4e1c28352938f0bd455349b584564f02274c55109d125563ba8954934300ec1e8497d8086503212cc27d04b125d621f92aa80bb118c02e494b870a518a457ca3b189d0ace37d82b2912702140c340e7806e039a122c4470489045601b81148fc7336ca79477388b241223aec463256d190e211926a8b5f0b04449456f884a44e220bc4431d6d0c4621e83108747154461942f986c6105a15fc3c9078a4922159c1dd0566013c15f877d14190afe15981dd0b5e0c0427b8a190ebe282c4be8a090952244a159c5af0566066c180802f003a068406d42b38b5e13dc21883c708520f1415982cd058a0e141c1837f0c860e8c5338a0512ea14d435684a313ce294c192905085670afc17c82b3009e15bc21984210c2e061a2b7c77d13690be615f85af05f60eec1aa856f05f10afe1d785af05f64f243ae8193057d1d761d785af27920be22d7c5af0eee013a0e0c1c1119d1b7636e819b034622f236ec031003a0094017894b032e4ee22d7c1dd142a013c36e932689ef013c27b85ae8dbb068c47e46d7896a2492321c43308620b3c1bf875c8b5f1dbc3b48a7e89ef013c27b864306021b5c8e6877313ca1a9436e8d5b0b5e28aa3b9c769009d16be45785c50b5d1b5e3b48a408b5f013c3b48a7313ca266c53d82dd0c4a16bc6d9886a8c871da43b98a6289ef0774857804e83bb0e5402781dd25dd0c368148a0283bb1b5c0ee8a2b0b9647ca0eec6d7009e29cc4d0830114821a8451591f3115e16a42e2899b14f60b8c13881bf0ab607743f286430fc50c0600e802f06022ad4186835d87860f1c27b835c8ef71f6c3bd49a18efe1e14531497d833e237249ac6b110cf0f0c1e384908fb71e143ba8a668f63) (q (ReplayFast.packedGroup 6 0x232c1968d0284eb068403b863d04ea24b472a41fd834201e403b87890eca041435182cb0b4a0e0c48388d30c3a0dbc1ea41df8d4634d4165419380f201dc3c481a10d8e1acc1e483c7053a1a4437683530dbe1d941e28193110a029c483837b07d60fcc467419380ee1b1c35983c9078e0a74348871503420b9c3b283c30d761a5c0fe88e680fb01e403b878900f9049603c80770f1216a403ec13d11f101e608288dd00f201dc018801d004a00bc9dc8193009e1c9403c807705ee13f447383c9078e013c3908715024a234c03e831911ae0a7c34886c90d86077c475407d80ee01e438a87210e520f0c03e42f780f201dc2188421078622f428086b105ee013c39487150e4a0494469832f00fb01f46428e7514d228ea1abc32d134d049603b80790e2a1c841e483c7053a1a4436486c3095610c421080cf20a9027e37386a7232902766548935123101e60928359006200bc00e80252772041446e8421013e027403b8785009e336c1ab88d3019e34d403c856a86af041446e8785009e01dc00e8421013e02741b08357252e1a9c246435780ee0074210809f013a0d841c1831906ad123608288dd00ee0f241e183c7115e395434883190dda235a1acc10511ba01dc00e8421024a027c04e836104ba490c5da93c90e72381435388d30eca241c58d873b06ea235c36f81bc824b041403b83c9078e049412e88dd176a1b0c35382f7009e1e1c48380af06ea1a445b587170dbe1bb446b81bd11a60bd415742b182ba23d20c7ce6d031e0ac20dec31910f639b40c7ce75101e19143f54125820a237408282f7009e336c0c78077037a0d840928e5506af39b432f8e7505422daa092c077031e06f408282f7009e336c1ab835916d60e0c03b836111ae1bb40928b1b069a230435388f506e61d6c47e438380ee235c31e952486b30a7c46b4357820a0bdc0278cdb00ee0c641ab8b6b053a234a1abc077031e06f41b0823a837b041417b804f19b601dc1e483c3078e0b2c457871716d60d5c3598b1b03790d5e16583c7020a0bdc0278cdb00ee0f241e188af0e2e39545b5818f240e0d5c353835116360e0c4d3435785960f1c082804f19b601dc1e483c3115e1c5c72a920716d61e8c9cb86af06ae0e0c4dc835906e61d6a1c1c32d12be0dfe30189de86b3269c092895886af278c19689be86a70dd41b78a0485f71ec49b68a0c85ef064c47842cd8ef61f6c50642cb84de232a0dece5511960c6c46b41a7923628f49dd84b10595063e082818f035d068608288dc832b1a542d686ba832704143c288dc80fb00c4017801d004a4ee403b843107920f1c21493970d22241c711807d1ce1063e03b8031003a009401793b9277624d447584a511cd04160c9810500ee239c17b818f01aa0bbc1a988b7032a271c1dd88fd0f2e12bc65488ea832b064c03b818f05de0d4c48382f7020a239c06a81bd117a108400e809d08620f1c21483c5059a0e0c8b59479034e230425184f5034223aa0c7c2f700ee041447386b1037a22f40c98421003a027421983c9006200ac0128429005e234c43384f52772065417d82cf058a0dfc7e388d7046e0c8c0c788ca85f70bdc03b810511ce1ac40c9804f07760aec17d939711fa1dc448342f780ee041447386b10326108400e81bd013a0d5c46588670e62061a0cac077003a00c4012802f0329064e1dc825d00ee05fc51d82f70d624e5c0c9432b87860f1c1ac42f7820a239a0f0c6b1272d06f603b810507860f1c47386b109fa12420cdc3c9078e0bdc14386c7027a1abc818413d87920f1424685a0820b041403b83c9006200741e38025005e04f4027819b0d8a1b9c1c281e1277206f43c086910d4e23f20f0c077033640444758385027a1b9c362810507920f1c0de86910d4e077e25388fc837b05fc03b82bb1476097413683bb06ae232a0cdc13d0327013c03b89070ede4f7447e413d80ee00c400e8025005e1e5c3ca813c80fb01f43fd410580ee00c400e8025005e2314082894b120e064c0cac7970f2a29ca0c9c077009e1dbc47e90330ba2238a082c8c508660f2421483c520ba18e481c85c911c503963148ab480fb142c2878c5111d501de082807d279e039403b81df12050416072810483030f0c1e386b9092105f63008a4082d710cc21092770c21039603b88c512060acc3b2807d00ee1a8c17781bd086610c4210801d004a05ac136838111960d3c93b861103c223d40be8e750d36235c19586e3117a1b7406b81810326066c47388c100f222dc27f84dd05d2355c3848cd503b2039444e417d884200744cb82370282027203ec90305661d9403e81950b5223f4469880509ee01dc351816b0702234c48181bd086610a418b832511ae40dc0be44f780fa041603b88c5020a240a0cac07703290bde94389950b7a29e213dc2f7238901f603b827b09ee1aa400e802500fa01e42e5858889ef09ec8f385cb11c509ee13d8433084218440de886d1cc50b76300899a84f701dc00e84330842184416e8317037a1a8c3f884f70f3209ec11b809d030210cc21086110a6a21b60f089028a6b10c42148535004a00c400e802f1d62241c9dc87fb8a2a230213dc01d0866108430881bd013e0ae413d448d886600740158025085200bc1e281d1091a18d2351c8c504e2237216ec0770786007401283c50ad601f420385cb1206) (ReplayFast.packedGroup 6 0x35ec1d0869f143613844ed80d70d81066e07780a7143e281c3c2804f00f21e941a8819500f203bc0538a1f140e1e1402787a514560f241e383c51446180434d819b130a0b8c2dc81c1144a3f0c4e583710e2227b481486d10025070651189850b72156c0df87e4833701e45158601032a041407780a7143e281c3c2804f0f4a336c03b82bf144a16ac0cd827d13960984313886910e619a20cdc3c9078e0f147768f051dc61b44348879f0e9a3bfa0cac079020a03bc0538a1f140e1e1402787a519b60f241e3825d04e209a44c289cb071e420c3a586910d56470c50d410581de029c50f8a070f0a013c3d28a2b084210cc51d8271130a03ec51186110c02330a03cc079147609740ca407981de281c0538a1f0f0a013c3c38a2919b60f241e3939716d61c5c359807913b604145d5888f207a0c641d4887a832b029c50f80ef140e1e14027878707920f0c1e282bb058e19f451d827104d209bc4c289cb135e3f0c0fa95270ba503be0538a1f00ee00c400e8025005e06540e080ef070a1e2c027819b053e0aec51d89ed0776199c0c581970d122ffc4b181130d81077e1e483c50c3a18947e08a248383065403b827f050a272c4d7834503fe27b20cdc78b272e013c35387811451065651582b301de1e3c0538a1f00ee06749514105a06e27b2077c0a7143e32a450e8077095a067448a40cb99524b42053c0a7020a28a40ca819b05ce0bb41708a07122a276c06a80cb143603bc2538a1c833701dc0e08a29145a1dbc02781c507920f1c1ca879d03362214443888f10d21fdc81e81df062e07cc4f6829f0dda07ec4ed86b30d220b3c43c41fb83e627b43768317145a10cc018801d004a10a4017832f065a1b044d784fb0c7a0d3431d89cb144616943168a2483e70c6418d89db1a6a26ba0efc3750ede0e6413789af1a6a4f8c4ed4195814e041451481c503be1d943c487911456281c34982e70d76221c44787f7207a07cc0ca82f105fa276c48a833105bd07ce03b825d050609f44d789cb066a33820e2c3c9078a16a42d890391449065605381051452077c3c88a0700ee10cc1e48429078a07f40388195207207ec51281c50b6218e44e582690c4e3c1a0cac0a700ee07f403881051452077c3c88a0705ce1e2451586930eca0f241e385a90d76223c81e819504ea15dc0f99029038a27b44e58269150509d605381051452077c3c48a2b0f22281c34982e70eca16a435d88870fee06540ae92d313b50656514869305ce16a435d888d10ee06520fec1051452029c0ef8791140e0b9c3c48a2b0d261d940fe8a1b04ea16a435d888d10ee0aa40caca230c020652154c1051452077c3c48a2b0d261e4450382e70eca16a435d888710b20f241e386b5205227b4371831f0e1617d40ae8b4a84eb28ac34983c907860f1481c8a250b621aec442886904ea288c35a858484eb0f141e49039144a0984a2f89ca83fb245425a8a28832b0f241e285a90ba63f0c2d289cb0c3a09a43344105820a28b43c682b3032a28aa082c0a705fe041451587930ed5041605382bf144a1894159876901f61e645118a070c021a6c1ba92d5114621447de40a7930a041451481fd14560acc3b287990f1a281c51682e304e20dd4053813d144a18942d981bf25aa4fe445240a7820a28a40fe8a2b05661e64503878d145a0dd4370898504e20b8c3b282750e5e203c053893107d6272c3128687144909d64c281fd1456041451482b30f32281c3c68a2d06ea09d44ed8317279109d6171869f0662181c39741fd820a28a400e802f181a1e4c18094bd01bd04164c286cb0b7a280408281df80ee013c3c181c18346281a082c105140e06860d18076820b1d944c282eb0b7a0f241e382711476041451586af0f1228b41ba819b111e40f41cc81c116d61a4438a81a102ba276a0e0c43308521b1c5d385d919c6189451241a1862e1abc18c832d13da26bc3068b1a83371aec34b832b143504161ca82eb0d960f241e386fb22b6248c3ce8887111e1fdc81e8a9913da1bcc81482d50d6a276c50d8331055101f61e183c70d6a2a8203dc4a7096a457a03cc5a907920f1433e86af00f6066a03bc079009e041403b88dd00fa1e0c47e81958d4e4e5c15d93b683270f241e289e680fb01e4027810511ba1dd4483407980f201dc1e483c70eca1e4c3c481a100fa162c0c982e703820a7435981df04ea241c85e837503fa0e6418b829516d61a4436f83eb114a22240ca82b0852b0b0c9ef42758b160f241e185a90b0a179a0fec80f014e204c44481a106ea064c173807d0eca1aec336862507d5077e0e081a100ee04140ef41c180f201dc3c48907032601f42c581a100f201dc3c4876506ea070416583830dca234c85e85b1073d07060c9807d0eca07f446981c1114a22242d88baa838306841ba819305ce01f42c5807900ee1e243b290bd11ae16c41f58bab12f619c4442832d10d2232c2c7863d038107f60d08375032601f42c5807900ee1e4c3b288d305ce0f241e1831912f616a43b685e6832701e403b879311f901f603c80770f2601f447e4125853a1acc348407d824a01f447c819303fa068403c80770f121d9448388d3118a0dd45d58295111a0cb449687e9119618f44e488ce83fb064c0fe86c7034201e403b87890eca10cc1e483c7085216942e1863b015e1c5c13a88d311ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc52542b3809e03fc0ee827d0f1a10c42148165092614e429d810503fa1084219809d0c220f1401282750b8a018431a81ff0a2e3d947d48f7d0c524b0ca7041ff83fa16a402780ff03ba1d9450c899d14fa0dcc0dfc271037e40d20b4c2b302d205be02780ff03ba09f43c6853b020a1084219809d0c220f1c1e2847f02de126c2a88f5f1eea1f1ca70416f890211ec23f810504fa07f42d4809d009e03fc0ee876514a2292452986bd0dc2009438485c51136292c31282b482d30acc23c8165020a07f402780ff03ba09f436884210866027430889230eca10c41e483c7005e0f1401287a109fe1714814812f08fe334c6688e4f173a1d3424d8f911416262c525816902de07fa159c47f08d611e40b2810503fa013c07f81dd04fa1b442108433013a1844491842905661e3401285c504c218d46618b9d0dbe12a4240890d1242249c48f82db8c4a311443042b389260414027842108660274308843108520f1427f85311ebe12547c841058602013c1e383c503fa03fc0ee827d020a127c368892305922e7424d874d03bf15543d0410583be041404e80ff0c022842082c1df020a013c07f81dd03fa09f4368809d07920f1c159837506de180453b902913f5041604e804f02090ace04e81df04b209c40fe804f01fe077413e86d10b52248c04e876508660f0c1e38429078a28ec5ce86df0c02292425684a9004a295c51b83cd0b8a1e34248881f14d618d453b8551107e19ac431846883bf013c07f81dd03fa09f436885a90eca285c4cd81df05661bac1e483c706ea0dbc1868a848567013c4cd827d03fa06fc53d85c5004909f604e804f01fe077401287a50f3a09843af874f04fa18040fe809d0baa162c15982db066a009402780ff03ba1e943ce875f04c243ec8c39126866b07f415982db013a17542c5804f01fe07743d2853b084210cc30880011d3e0c8622694e1251a0a9a16dc025009e03fc0ee87a50f3a1d7c130853b084210cc04e861100ee0f147aa8d4508a64bcc41e883b0e923f641a090fb079e22d40008dd3015a02d41348ee285670f1401283c30ad109f602780ff03ba1e7401287a50ebe0984159409d879209f435a83c7013a40a41e181fd0b52013c07f81dd078a009413084090b9e172c2e080610f4a1d7c1908341066a0b6c4cc434181fe44a219ac27113fd0c8602782b2813b07f402780ff03ba02743ce42e184e2282213ec04f01fe07740fe80250b961e94170802484f703fc027827a83434004974883a81ff013c0d0802501fe0074017832105fa09f2142c077050a0d549af432d878e0f14295849a864310c421080d781ae14140c042db9e22262a159ca5114fe12bc492417d82fa28da12cc601123d03fe07f8259009e0c0416d832105650c06130802481ff0964027878f0566290403b80ff033a0c0216dc2db14fd0c863c8891a860324942598a6285f701dc2198421050a185a12cc1a104b10b6e36b8a4085ab4e848f142cd84ea009212cc02500ee096448d804f003a00bc06f86c3086610c414e86ad173a1be41a0801d005e13c2143c3c9078a179c81c828685630f1c1e281a7147a246c52e84a526b2293a0ffc271073903be5068271131d02762e58024809f07fc16a82fb013a0b34027409d85aa07fc012807704ea01cc0778725013903be16a81ff05f6066c16d802504ea0ac407793c9026201dc18082cb012e08e216dc29f0dda0b6a180c077078a39ac73a8e6d102e197c6c380b51ca90ac617d82d519b603bc012807707920f1c1b087270e2e0b141638a3b19860974158825100ea086485542fd832e01da17dc077032e03ba17bc37f13450bae0298ec485cf12f488240ef804a007401782e704c20bac36180d901de1c548e642eb85aa009413081ff096d0b9e012807707860f1412982d503fe0272170c26100ee0074017819901b50b5601782d5004a098400e832b01b50b7e14591bb05950b7603b83c3078a101c20480750ba90b6e36186a717390b560cc807685970c844f5835713ad0ac603b8421003a02ec154c15701450a961e483c30fa50a0e2a7854b1d3109fe00e802f04fb098406c41ff804a0f0c1e281ff03c20b2415d89bd04c24edc5d784f5095509d61e28a6484c301dc12cc3c3078a094a0ffc02500ee0f0c1e281ff04a701cc20441ff8d8a1b9c077825283fb47cc01241fb886210a43a6852e83e7263c4c5851112ad077e50b8271133501e60ef8a1700f227620efc1df13ca0cb44e141df866a0d0a0e0c2711a4506f618289a6814f029c53f419b85f61e8c0274195832a25b42878968832b145428b8a44831f2664402897e824b176c2d285d2820b0b744c940ff80ee068c0ee40ef87920f1c09240cf87860f1ca2a40a78c0a26fa03cc2a506720d0a018c6af272d00960778a07014e287c03b843308521e1402780790f4228b43d18375004a09c4134826f130a272c4d782bf03be18f469a863513da276c12c86e503e60b6c4b180ff07d500960538a1f01de281c3c2804f00f21e843d186a7145a0dd466d83c9006200741e38025005e28ec5b587170d221b7c376871513da06f44ed818f063a1b04067809c80f303bc0538a1f140e1e140278cdb086610841e48031003a0f1c012802f00f228ac3d28105032a066c2fa861101f61aa44c290290d220b8c4f686df063e2a0c40888590e16) (ReplayFast.packedGroup 6 0x26e20e2c3c325062c720dfc3c30b52160c2e6419b84fe00aa0c7c3c3078a101c015407b80f617d401583c907860074017858702ba1ad40b7c26101bd01ee2c5807a82d31acc9cb819a827b00dc52a40e9804a05fc1e183c70d6203a42484125975e0ac203dc2dd005500c61098031172e01ec15b80a6820b00941e18e57044639a207fc0250786087473482130842007401283c305520b62053c025055501ee0188213172e00941e18e85043a01e6012817f07920f0c1e38c171cd2306c38b4031842610cc21080310c2e00c4012817f0e26084c1e183c7226e027460d905e8063084c01883c3054a4a0c0ae807b062e01e458e832880f701ec10980250786029c742407b804a05fc3b283c3192227943028e84806300ac03b80310b9e4e1a018c03100f600940bf876501fe05740c740ff854a266c19c815d12fd00c603d8213005600940bf843308420f0c30b80310b9e32846518b6a806310cc21082130c2e02742c5802502fe10cc1e1842900622dac31a8105133903ee012817f0e4e0f0c6428c8716d501ee109807b0b5244da03dc5a904ad00ae0158a1b00f600ac50d91c3004a05fc3b287990f1a1e4c5038a2d14560dd407d8fc5130a09c40928a250c4a16cc96a88a701fe0e6a092c5bf027903ee012817f0f2628ac3c68a2d0dc21e645038375086610841e184290c22288c30080fb1e8a049415f898504e21a1c4e5863b0c523d2a092ca2d004a10cc1e18429144a18d43128f4a81f716a42d5813d144901ee03d8a2881d31c545ce40cb804a05fc1e38429078a126c24f80f70e9a3b22027c259124900ae01586b50d56013a015c02b024a0274012817f08660f0c1e383c5173a05a43a6849b143a032c8d580e91e46125479f40cb80560f241e38169205227b4012817f024a02745ce871514561d94218842101961e3c07d878d140e2614817827113b61a7ca7f4169824a02745ce8169027a16a40b785bf019505be015802502fe1c5451586df024a13543b28a2301d21a6c384889b101a15b20b4ca2d086610a451286350c4a009490f40ff8bea0d42065c125005602745ce80cb01fd04960128433078610a436386c5174e289451681058c4a32b207fca2909aa00940bf87650dbe1c5451586930e12226c444915b130a071435d8bab05da276c06a8914819700ac04e80ff09ea07840658a1e81ff28a41e183c90bea15fc2d486b5005600940bf8765145603fc03e894102ba276c19d8804813b00941e1809c81ff00940bf843108420f241e38a2b0f3640bc8148b4a809f00ac01283c3009e03fc1438ca301d103fe027802b0ba61b1c074c02502fe0f0c511860114561ac438a8b9d013b326c1ec80ae809f00ac012817f086646ac1e183c7078a3c8c5148a230b6e3d1409283a30936514c79f402b804a05fc3b2843308420f0c1e38935019e12440c086110d5628ac5148a2313b616dc402833b06620ce44a08a07050a26ba012c02b00ee0b3403a802480570c0407f804f03ba03a43d0810503fa09f43688421086602743088923078e0f146618b9d0e9a126c015891881df14fc93f402b8792013c07f81dd03fa09f436883c701d21e848148105084210cc04e8611124610c41e1802b08521244817915704f639d2074c1fd009e03fc0ee827d0da20f0c1e380e90aae1242074c301009e03fc0ee827d0f1a03bc0fe8433013a10a40748915124a249c48f89170b8a1b8434e847b0c6a0b6c49040e9809e03fc0ee827d0f1a14ec07780e9020a07f42d4842108660274308876508520f140b48a4105c2282452186e106ea00942e2863514721894335927f1ed905a6254816e81df03a41e2895701de148c4c581691312009413084a9121905a602780ff03ba09f4077878d133a266c04e89930d36260c082830106ba243449582e5066e0e1a077c04f133602744c9869b01d2255c07f8983020a07f40ee827d0da2108421986110eca10c41e483c3078e00943d085c520520cb44ca898113161afc2ad82970dc60c7c73a835f113620dc235898920f21242074c10503fa013c07f81dd04fa1b442108433013a1844491843107920f0c1e3802b08520f140b28169037e1e848148275093603bc074899b130207cc4c4831f19be12448ab8e7481df0acc0df80ff141a0c04256891281d30acc13a81bf02d204140fe804f01fe077413e86d1084210cc04e861108620f0c1e380e904d60b84077890f09221444282815f1be103a617182b301d209d41e4804f01fe07740fe827d0da20f1c0df87a1205200942e2810512461d9451d8b9d0dbe0ad414b82c9063e0c34541869b27c90c361b9809d009e03fc0ee8765073a29aa164c373009e03fc0ee8765073a29ea15ac37301d21084219809d009e184407f81dd0eca27dc4fe851119ba0e72159c1fd009e03fc0ee827d078e0f1413a849b07921b440df87a1205202745058a51131629244f9827106e60b8c388427581fe013c0ee81bf0f4205940fe827d0da2248c21883c708520f1429881ff8e9a127c1648b9c837f05a408281fd009e03fc0ee827d0da216a42108433013a1844491876507860f1c1e2878d004a171413a8cc300c22e740ff86df06fa06fc24d850b0aa21d1424888a513120b845048a390fce0b8c63f41bf809e03fc0ee827d0f1a07f415980250b8a09d403081ff06fa16a43b28a0b1316)) (q (ReplayFast.packedGroup 6 0x1ee458a419b809a3f64412933728964af20b4c039089a494c08287cb02d211a20ccc4c12565065698b83d083274314245815f221e2ff4188418f90864c3a0c0c665002505fe01b8217280d05f60ec8ae882df1d445bb416b8c96004a0b4c7492582462a0aec1392185052e33d84d2824b1c4c8d641058096114c41d883f1fb21ee405680ab174a0c1c88b40ff827e1fe207dc29905361e9a074c1c90b86408a072c53b0bea0a8439285750afa19e422190bb210d037e39284430a1a084ca579315086a2b9a06bd16320c1033e0b6845d026a3f6a065c5ed23b249f2053c6b5214502766dc8349029d01f624c900480f7052c26380c1241e4d248048445031a141203cc64b014901de3fc913b09a22c72027c01d249e2b543ff403185e249da017c01d039a074c019402b877e12ec875402580ae075200ec01d005600940bf843308420f0c1e38429078a00bc03b878d080e172c2e286110c6a013c285849b00623c8c7a58495149618945294031809e00940bf801d00ee10cc3c6842900560f0c1e284070b8a18d4018849526263c92027c02502fe007403b84330f1a10a401583c3078a101c2e286350da20f1c03d804f092215447a086451e55013e03c801d00560f0c1e284070b9600bc130807b009e12a40be407b804a05fc00e807708661e34214802b07860f1420385c50c6a108401785cb0c2214ec7918f4b1e5e115c07292c308d101e6012817f003a01dc219802b07860f142038421005e172c30880310aaa3cfa018c02502fe01dc1e283c70062155424d4031803a00ac1e183c5080e172c017803080ef0074012817f031e1b4403c809d00ed01e600e86c3004a05fc1e383c5093607fc6544077805e0074361802b004a05fc219842107860f142e586d10c222e740fd8e851cf63a0424a803194a21804524402f804a0f0c60b801d005600940bf87930f0e32a4361807707860f14074825312310076015843308420f0c1e2802f00f2007430885c1080d007603c8031004a05fc3d2801d005609844908a79006201e4012817f0f3a1d7c2578a4a80f300c4017801d01f601e4509807b053a0a7c4f0831913f901ee00e807900f62964017802502fe1c7c21883c308522dac9cb86c91c4629f4525850f193d01ee00e807914f200bc012817f0bea0f0c1958aa314722dac36484a7149501e6017802502fe17d41e186c715462daa018c02f004a05fc01887970e4a01e4363807a80f300940bf80310f16007453e802f0e4a1e5c03c807b81be2daa03cc02500ee10c41e184290d92388c64f818b032900c6017803105fa066a018c2ef0866108430b834f02d500be00e802b005e01ec01885cf032626ec5358603014d00c603d802f003a00ac01885c11376029c30282a514f500c60178025078600c415c8e84806300941e18e85005e01ec646802502fe0f241e38079053a1acc6448717055e00c4179832b01fe24444d884b5137d01e6017807b191a009403b83c305ee01e460b807d173a1bb416580ff134e0c8c0cb892e80fb00bc03c831705ee01ec2d486b100fa0b7c017802502fe1e5c07f81a7137d01f6012817f0eca01dc1e18e57020a26fc4bc89b117560704443819d0fee31b4488407b84ae0a1c009407387661e92017c02b07860f14204807b0426009403b83c3005e04c404b80cb00e6197c05c8d9c80e704c4015807700e600941e183c501221ef48588825107a191403e8f2525e600940bf807707860f142a185491e3e3c740cb942880fb0074226807c819700ac03b8073003a00941e183c51e46371422680910f7a42c4412883d00fb0f948ac8468805f00ac03b80730cde00bc03dc02526a100c614e802502fe05a43d2402f814e0574015807707860f1416e84090d8e00c405a801d005e14ec03d844d0c3101ee01283c3078a197c7654031806200941e183c51cf500c6109801d089a00c41538829107e11a429d802e80630004226802507860f14017853b10de2342017c29d0862108415880e901ad007600e807d0b1600ac0ae82dc803b00c421984210c2e009406583c31cd2007403e8421086600c4308802502fe032c0b582ef0f3a0f2435b83c7205201dc3d28199127a24e418f8952803b01f4018802502fe032c0b582f308620074017813100f6036a065c07d00560074017835b04c2036c03e802502fe10c403dc743030100c603e829d004a05fc0188727052a2daa018c07d053a1acc9cb807b0062162c0128433078610a40df86351e8a3d2c065815d1a6a1752065c625138901f603d8031004a05fc03b83c907860f1c0cd807d019e329465380cb0e2e025c0a38e751c6e40840de40cf80fa033c0cd802502fe01dc39280df16d6065c66d40df87860492067c02b003a00bc195816e80fb01dc0cd81c5012e032c015801d005e05bc21084330c2201f403b8097004a05fc3d282fb06aa08c2065c19b026201ec018858b0056009403b83c3003a00bc6528ca7037e37147a281dd0baa078469e807301be1ad403e80cf173a032c25541e18b1601ec1e18025037e3d14018819b026207742ea83c51e460f2400e802f009a00dc8c687c10f72019407e80df0d6a161a0eec3c3078a0094791802b00ee075c03a8d3d009a00dc455918c838b01ec018802502fe1d944df89a313861a645b381bf1756201444683170686327443281c520ce) (q (ReplayFast.packedGroup 6 0x4a5405e846504124f1c41d94e10a9a060473340bd8bd605442239295002602f433290011cbd02f6226883b1df60cb200ac01522ce111c212841f01660a640b48151020e4f1c41d94e10a762e9c0d78a0323c63bdc333879f06863e7a00ac299033602dc8b7815123fe3a142d48299033605a494a8425083e054405b825d0086070c01c804d089a0efc9e387b5103620ec99d8ba526f641c41e894e105d21a8405e853b0366005483241c38532066c0b49295084a107c05b815123fe355c9e381c31076357ca7087730a9a35aa0e1c15125f2010c0fe80ef1a12059406090f4833705a40a8819b038617ac195944104ae0cb67ec93c724ca10ac23281652226253c69681fd19f90cae68c81c303360cac19642a7879611341f182a6865700e410681690bd6111c0298151010a1194104837d112a4f1c9bd83d10f6a11e42b2933b0b7603f481f80dc8387066c14c832b28820f0a0cdc16906ee0ea40cd81c320024bcc2a68e81048b082474441c390763f644a78e5683370ea410681690bd6111c1bb82990542054404285790fea4a84177819b23c617ac41e883b10923f649e392650856059488993f70a9209120cdc25702d217ac3fa80430af201ac1068299054205447ec819b278e499436286e7013e18c40b281c287530ea41bb43c384c234c21d4c29923c620ec7ec894f1cc50dde195829906e239fc10681690bd60a6415080850af21fd495082ef065b0cb43cf8ef2865b09fc75241c3865a45fc2ea8c4d0ea61e2c3c481c316110cae14c8ea885df11941be832b0e6e164c92f429982d20544021844d0bea0bbc8399167020e02cc20f842506ee4e2c0f78ba7215a48445018021009249f40d791f701b2161c29d93c908d2175414c883a873f05948a142ef82d20ddc1cf82ef25290e7e0a8816906ee02dc8b79295083e109422693c70f6a20ec234865b0a7634640298e7f26763ab407e929e86ef05a41bb865f07360e763cf8e5e8737478c41d8fd9104a499489381650b160e1e8a38896870b12f43838ef086fb11941be437389960aca0b4c38506e605a48b384471d7905a61b9838502d20e1c6b44373870a05a41f1815100860dcc8ff80b7271645bc68f8107073307bc85692110042015c93e91f701b2169c2c394e286e70e640a880b306e6095492982490f963f64548918b10761364a704399870a05a41cc4373870a0e6c8b3844706e50e6e1c28169070e355a1ccc38728ed0e160c78151016e45bc32281691a42041c0f792110d06280c0d7920503490b56914916b24cd063e322865f1cc905a62d48169031e0b5432283851d550e56292941b1c290e1622683bf188a3a1c01c8384871f14ec8324385816e4e2c12e852518920414a0d90011c2a0dd65078eb285ab05a40c78645089a0dd432f8a711dad063e0b4864522de02dc0c74169870a0b541c785a90ca6310461e8ea902d23a121c7c38505aa11347a58a711f390b561c2916f016e0e3c32982d51ded0e3e78582611f390e1e021815116660e141aa8d3304c235621c2c04302a22ccc0c7865305aa39720c7ce65009a11340c78eaa87070e4493d437f8cb637b21bec4cb0be60aca1bdcdef1be247f467843758cbe3be21b9c6531ded0dc622384411e710dbe32d8cf886c31cfc31b435fa69236020c9c08503250d7623284c11c46111404282b90be6057c08792b886b717ac8d4435980263a1c8fe8d2086af3d243338ed286ab194c68743538cbe504a1a8c6451b2d0d3e2928e54869b44244234345890e0c2c87343438ee63e421a0c65f1de90cee1e5836b0b06102c57143398972498219ac4651752388a196c7ef254244b2153c409054d0c464128310854f20fc3dc804d0072474c41e883b0e9220941e890d3054d0cae23282bf06510c463ea83108217040c16b810b29210ca62328ba71ff20aca191c6531d0d0c469e384651b210c366b884bd23150c1e2f28830860308fc83e42fd84561c6c96542fb8a8621ba17bd1e308ca217a179c70713e10bbe20f842510be478a176c165047a44d200ec01d18710b9600e8be685c700745ab40f1803a03c2170c01d155103d600e80f481f3007407c42df803a409a16ec01d24590b6e00e9212859b007456a42cb803a15c2164c01d26fd0afe00e86e88573007496242b7803a453a15ac01d1fe10ace00e843a8067007401942b18e620aae22682ab0426243c450931508f214eca2342ab9fba20f4a70853b0a190aa685887ed15ad0a9611e8068853717ac8f442998b16461214bd3010799014602891b6801f08fc0074295897a49849384287860648a2142c4890af61fba0e0d0c50382103a13fd4d1129d003e18284bf02da47e43e587d70fda003c091427d82da09ee2a3927e84eb40dc31b426b8cbe39d2130c94f04b33f6412bc83b23c5094e7f2883a841317ac3b941ff8e06153484892f283fb05b407741fb900612f40089480801f003c10441f3a2e244ba0f0c6f706250776008941a83b311fc2a492fc83ab195c00941c1a012443c64790c50b8209e492581c0839b013426088190aa207346da41d38452548a0e6c165092602ac28992ea83931b1c92541c5888a21520e0c22908da11140af9009221e431424582790af615cc2e08637037a42ec28386e70f121cd20dfc47916ea4dea0dec501257243a499590ba834f4c3c41d883f104a) (ReplayFast.packedGroup 6 0xc3205ec015075233a4026801501790ea600a91fd06770d4c6d442ed82fe0814732817f05da0ea46878e5d006e4a6c19d43a9872a05fc00991fd073b1914731439b830e21ba176c39502fe0bb40b38e5e85db0bb40bf901b1a1d0bb6176839582fe395a1c7c1550e850dee38780ac86ab1c4c3ce417f86aa0814329817e86ef477c1acc1671d6105fe32f8ebd02fe0d621b0c415089a1524234883b077e201a1aac205002a50da1a1ca0f1add0cee80d884f0686397a176d095002509f62f591aa817b02f40b38da484c3197c6ca42578e3e1842122c037158d0816009826104ae42541028e5704fa199c1228e8484fb1e7c740420584c2095c84a8e570676095c130801504fa367432f8dc5040a370410486671b91081600a82050cce35d46e484c7028a1d0a13ec061002a10f48fe8041080a4c941ed857b09060bb41508da917f20d5413e837a86ab00541f1850b092a150c40a86671732155c6ff42ed880a10f402083db09064c942bd91fd002a1e7c32f8c0717c6369413ecb13112608d44d6425784c200541f180bb04fa0bb41aa836108123b5446f879f04ad0d866878e63181230149a1821312e90d566878c09180a087c9a142ed84fa005405d826106760bb41f184091d0a1e7c46f82cd1d010bb600a82ed06aa347a176c43d006e199c3cf929b1c56084c11089751cea3afc2748eb084fb098400a827d19d236741768da906ab17ac4ba87f50e6208c2176c015089a1e7c32d8da5039a399a13ec0151b12098432f801523be3652130c01304c20bb413e8e7f1cba47f419d8ea884c3004c13082ed04fa1e7c72b91fd1cc6113472f85ff0687283c70143418bd6318219dc44d00090cb68ae8c6086574eac73442ed84fa00541768d9d1b4e368c8fe8da90f3e0e6c6d242ed802a09846c74285904e214c142429980a63f6441280ad05da4992142c3e90a32162c1b0427d84fa343c13e82611a3109f614c803704fa04c488d427d853200dc13e801501761134195832d1dee3b3c77a897504260a12196c0531d5239fc0098975042642cc715826723610cae19591e3006e014c22683bf107a20ec41f90b11fb203ec3dc8c090a110cae02982e9a3c60a9e41e883f21621ee4715826d19010a6600a8d8504fa004c00a8d890cce00546ca8d990bd654b44ba42859c5621bc858838e84fb09f432f8d0e84fb0a1414c865f1cba30246028e0304fa213a14cc0150cbe3612142ca0f0cbe0e7213ed0b101cd094e38a8504838b050405b914c837f546c88a8e7482fb055ca7e415f84a64002033c82729d101460298050802b0054033809da6920304263815f201211140218185031a0364282809d241d02f622688ac80cf02f4033817d038a1e7c32b81be838b02bc0218015200e154c0b3835d26ed06fe0be80bd015e010c00a900700ce3b446348efd221e0a142b9865b2176399c2ab81c482fb0054021817d200e02f40df839c80cf05f405e8067002a010c8038e2705323b540b3827c8533010c00a80bd00ce401c0df827d840a3bfa0dfc039037e42e20bec0bd002a010c8639007015e33f405e80671a62014c00a83bf0c8a178c32d8d3324f2399c696855106b902f632f801504ba02f40338c8f04663a142458c950cce3afa05ec0bd0cbe199401c8949129e4dec1e887cd0d421ee4414817d174902f605e90c7002902f603380bc83fb154c1ae40bd8cbe347a033c01502be010c2fa8b330542019c05e8c0b02c7064c72b40bd817a0602033c0bd002a057c021816300f62ccc04290c703fa019c0b581fd089a09f477d94e11cca150c1668e5e84fb3c1c7128205059a3bf2033c039009a46cc03387b70f6a1ee43a4883f26f6423ca7041fd9a1e19943298d071ace08141668d5c817b00540af80431666477c05e81fd1cad095e1668ed083fb0054021816300f6477c05e8323010a0b3470382051d0102f60fe80bd002a010c0af90c70bea0a8459982a729c214ec07783e683fb02f400a815f218e17d415080850ca6199c15394e10a7603bc76082cd0a863ad2077c7250cf22fda05ec043002a057c8638b3306aa010c00a815f218e058c03d85f505422ccc04280bd177e34cc67e8bf7059a399c13e8d2c817b00540af90c70bea0a8405e8bd517ee199c6b640bd802a0214166815f218e199c2fa82a112ca53842a18bcd17ee358a00ac299002a02f407792950882195c74240ef853207f400ac0bd002a0a645658447252a199432585f50542111c04283e31cae302c7328a21173e0e7205ec0ef017a0a6432b8ea8817b02f4077829905d202d4325815122ce041c20f8423084a095c29d81af1406195c6214257a71611341df927f04ae059475e913b07290ba614c80ef03f90a6600a801284af113442f846881df2b2c05ec0bd002a0f8c0778257053202dc19d8ea88533199432b8ef684af03bc05e801507c63e5c12b80b70675095e00a80ef017a0d047cb40ef82a202f400a83cb07c6102c22680ef04ae02dc9c5833b152e39d409b8e131a3e283c77d90011d61095e07780bd03fb19940e1c6571cc503be0a880bd002a0f2c1f1840b0086070c05b938b06762a5c73a81371ca2030450790f51f46059407741c3817a00542268a711a5e197c6b241698cca343a05ec447002a4a540b480bd0367004c0cdc6651cb905a6009864b0cca399205ec5eb088e)))) (q (q (ReplayFast.packedGroup 6 0x37746d0801500a6116444c87cd1052442c6ed82090919129e741863882970afc0a587368947021c92082b2866f2d645b08337165112466d0848d8cc6378a240cab70b6e2aea23dc47b1a2d11f622387ef0b761ac415f873688f746cc72d446d807222a41e8446b8ef2359a22bd291239504863eb90b1026a0482226ccfb026a07e221dc0370f7d10ce3228d308863192c3308d6c8853191479d44218cae3b4a14cc4350531102e3258f1487e704e472a43eb8cca3e5a102c10704090f3e332901686eb19947a3437390fe0ee466d8199103250a40bb86d329aa4ca42cc8fca86b717749e343118cca370a13ac7572081080629f90e4838740dc07f4195897a5192033c65719e901362f78372802b0054033804d032a195c6ca4195809a00541008d8f00ce070c6cb85eb04ea339c3308d99041246ac6c885650622362401c819486232f845ee81a7218909d600a804d0402363c03386650cc236148708d988403080400a804d04ea3644033820905ef19846cc4275840217ac13a428d8cca361213ad001107600540268053062108060268067002a192c6cb41cd82a6425a0dac64b19ed069e221872506b6155c2be857507ae4dc208dc6611bfd0136033811b009a00dc22681a6809b046c01b80670cca0f8c2d48061081e47440268015089a073480d828d0e9206d42f5820104ea119410493c70f6a20ec032846926f212cc29d8ead079e3e0c862921484eb17ac7528c2b043639c2100ce5d1cbe02ec46f82cc836b046c033864b23a2073480d8eab1d664bdc9fd411b889a0efc08d83eb05ee08048fa8135097a057c740854923c610fc41e81b52162084c048420185ee0fac10085eb0236478c3cf883b1c1e04be0608fd9104a4f1c7ef9265224e10ac11e81650b16052413a812e85ef0fac10085eb05ee046a100c0670c96046c22683bf23c620f441d90b11fb23f7c1ba82011c290dd6033864b0f3e0dd21f5c11b089a0efc8f1883d107642c47ec8fdf07d6080609a9289040202421f5c06707d6195c0bf43eb8f3e046c2268eb123c617fc41e8c8b1c1d0d6610981b4823711343cf81cd06b217ac08d8ea508ca08249e383e9a9f23ab208dc1cd06b217ac08d8067089a110c61583e908ca082416d9311278e086c3de883b01224de40998e1687d3046c3cf80671a3619848708eb48753198475a435982361e7c033864b1d563acc6908c4b04f702e41d441cd8f3e019c08d86571d520d640e641c38c96019a08dc067089a09ec0e183e90a9211a441d8fd9104a192c7ef91270f3e399411e858b1cbe17ac08d427b80ce1e7c0e186651cba09ec72f81671cad070e03381c307d3199403343e7887e03941ad43d9890648fc3a5879b0f420f561db86da878f2c4494c43c38aae30ba1b0ca0f1d010c862be857511710c1e2b289a0839b047c742411d842e395a05ecbd70a0d020e08e926480cf02f40418015089a0f0c01c8361078e005404180671b2e119422680bd0982154c0e688350641019e00a8083089a02f41e383c300722f6c5ef83bf0c8a3654327939f1b32206c41d937b07a2538423c86a100ce46046c784d708fa0c1a1e1c3c7017a01340418015089a0efc1ea8d8f0786365c987883d10760c4450785dd251235ba1e1c083002a0f546c783c7017a11341df930f107a20ec5078fd9104a35bc7ef83c326e90f5600a80831b12059c1e3c01501060f1c6c843cd88f22ee2130c55704c10a563228294878f406c05e42958c9e37fa05ec083002a1134029879f1b220a546ca80bd1b2e17ac1048311064353e46cc40bd802602f40418015052a36543cf8d9100a611341df83c71b1e4c3c2a4883d10760c847ec8a0f1fbe0f0c6b743c78aa60f1c3278d98878f097405783c582aa03ba14ac015010602f467380130f3e364405c81ef17c20974057844d077e283c8568d6f21ba413414a8d8e878718ac9444377821a40aa07dc5e324f1020e05e80a50105039e84b90d08107004c05e825d089a0efc05780e700a6020c01b8a3504260ddc52383c3261e20ec41f8fd9104a03ec3dc93750d7e097a1e1cc311d5215e4609917c86ef1e7c523837681071e7c00980bd07860f141e380831a32347c2bc8a0f13f2477467d43c9897a21021e3c0bd00261e7c1e183c50106113468c85ff141e33ea1e2c0831a350f0e009879f02ce425468d417f941e384a073c0bd04ba305460c817f1cfe1e7c74083c31a26039c858884f141e381a1e1c0bd002605fc73f83c30426306c12e80af03de02e48f1883b215a3f6486e903b1fbd0f0e8f1879f107a3a0450790b1228a381a0bfc3c3078a3a143cf817f1d010f161e18015245d0f0e60c8c15183602f412e93431a2602e43cf8e8107530554501904c872b08ac983430d8a9e35b2158c3b9216a10f4245815503790aae12e80af03de01042ec8a2684c315e412e80af07721cf48d58cdb253905fe97b9214817b00540bf8d8502fe02f4226803b04c20c3413dc81705560ac43928e551cce04cc7018a0f2692397c0b2827a861b22c472e4261817a00540c384f282ff05fc186826086c322c46c7430d802a194c6cb85eb089a014c188879f107636449bc87731b3109860bf801504c10bb60aa8bf6840b066440c815517a605dc24f417fa38e02f600a844d040a05fc1ca82ed1b56369c05e8da306c24c3c6d2883d141e) (ReplayFast.packedGroup 6 0x7d48dc43a7a03e0e968dc81f50582127219bc43f25b22534200805921fa15d42318be5014e11bc02e804123fa041c7ca91b903ea0b04178849d1d8e49a43ab93cd0db10a6e027829b1d150bf63318f588537013c06391fd002607ae3328e58824310048bb911f00ba3f9a063c04f018e469c74540c7809e469c74680b923fa250c2f5804f0536469c21f80c705b6041c090822b075e53c487992cb17263f347f041219b16114c7358e0923c6086c00881211079031e4a185eb009e0a6c5d391a708a6031c0f582fc818f02e44a1843f0bd626d4063855912ba23b214dc4631d1a118c232842f0bd63084063829b05fb0bf419b8e711c5e0e0e09a815e866f04e4747815f1c110bf66d88dcf1aee0be609b815e85231bec55241eb820e17ac5d380b9008210fc04384d7094612349ec813f23b218441da81eb13a211e40d281af09721bec148804902ca14ec272823d108e3f6405840c7817210fc11582fd072a1f64879824d03d648cc063429b81824f6409f82f907ae01aa147c24f0ea60e9c92841d9849e0e94147412f897a11fc2a481d9025e139a100c83d10920802142c215026e4e44a528808845f1bec100413d9d9a368409e8e1e841317ac2328643056507ce9b09400827b00ec03440f5820e00fc50181a501ea0e0c8d740eb820e443c2458155213200c406e40c7849e0104a6a923f21a2031c01940d98e4e300a04fc167064101ae20f842b241e1842028c613257e47ba027c0eb1776138407585eb009e30ac11580d90b5225d40758015013d013e00a8d8d009e01ac028409f814a39f2035c0d9002a39b4075825d015e17ac03591fd0af21fd412d81f3026204e465c8d49018227e4907842b09a24104948813d013e164ca3041f3812217ac27e406b941e005407580d904b600541f187bd21623f647ef823d00a6116463c8f2b1e5212ec29e84950509013e2708051009e1ef400a825b21e24ce426c404f80a6131c0a28743010e17ac22182b308963f6441292651fbe059411e812b009e466a028c0151c1608bc00a80511b1a005412d846501b203ac2f581f322fa15e43fa804700d6123c104902d208107ce00a829a80a3005473680511bb6376422a816d060a04dc02981f2845f00541178d8d0bd6110c15c846501d62e9c00a8e6d0266059c19b429b87c60a6c3de43e3a67239f219bc3e304f60554204893e845f00547058015045e014600a8e6d0266096c0288e9a845f068c6ed405180a23f94001919c825f211c00194f6821704dc6bc40eb802a396c097810b045e03641f18337088e17ac0428465056613245d3837d041a010c0a88b0f20be16ec17786b325421ac4353840901ba03842e985db244e03aa19bc015045e253c3e6882926aa345a117cacb0217042c270412f821604bc00a809d1b1904be2f584430216138404282b9002a3a6c0d1812e832f08bc5fd412f802a382a085c12f02160cdc0cb90f109b9065e19b8197025e042c27b91c7002a0f8c28781a380a6068a287c155054638cc60083208777382c8db8e9a832f0cdc097810b011200541f192f71cda0884118887f0bd6110c15a92f7132e39b415c85531796231c4d2909b072e26a40c581970776433426f82c1137914361188bca89372d3c11843218082041c0aa8bd30916443c24d8320825f04bc19b44f3826a3792097c0152392345a085c10b01b217ac00a91fd09e63b3489991fb103604d40978e1e89eb283c70f44f381b200548fe84f2891b030409f91ea881f12ec4f7432986fa0ca20d1d4d1236d036606c810b802a3a6206cc1a3002a0f8c029810b1382123427a80d9081e345c7058e9b006e033a06cc3e3087e28844e0813f0bd6005409787bd0f6a0304023843f1a2e30a401b8e2b222e4904046821301fa04b409c92cb01b20d2473644f5802600540d1810b091a0cdc27a850d1c162b7474d450d8172119421f84590bd600541df8e0b026a048410493c720821f2c7518d1d0f7a1d5c3ac8fdf0d9a024418a85b489eb042c21f82db0346123419b89c107c64f6409f881509ea13da27ec12f0f7913d605c80151852135c24a8e6d02722a6a246c10b09ea123227bc0151d35103e21f8a210aea011c2f58465174e3f843ab9291081e158227ac01523423632278ca030349135e05c843f04561f640a1839521e607940f5824f248249ba085c015091a13c408584d7002a39f400a84f509ee13ee09a8e0a89ef00ec02985eb002a04bc3da881b134244f468b44f580763fbc973410b89e212340d180af002a39f402985eb002a00ec0858e6d04b604e4049890f0f7a11e49e393d908ca382c0678e9a821702e400a822b0fb2054c1ca81e5047a093c7ef87cb0e9244346148479021513c62468bbb09c300546c644d7814a3cb2246c1a3066f005472d41a3802a068c7b9801500a6116444c87cd10521f547b8820909ad068e24684f1087e097400a83e3041a39b48b7916702a2103c0fb847b144214dc594860d16c20cdc27081a316b51236278825d091a10fc0298459002a226451f87cd026a20a4705910b05b63a6a278c0151d32004c12e801509e21234279d1c71cf913c600a8e7d088e014c00a91671fae345a26ed1c709b3005473e44d78cc63de2265c6631e6512de99a84af8d16134c33d85848187030c06084d2895b021c060803289571e24964448d802a)) (q (ReplayFast.packedGroup 6 0x1d4c1dc828b03ae489457681310aca07d4255861282270484229804f1d1a118c0898e5d0cca004c8e78597047a082c56887511fb20fa2089c1211b1e00dc2f5822f1cfe10fc15a8e0d02260a0c7568341136a08f40348e6e822700dc2f5843f056a38340258453186217d4150936925e621bc07e883d107620fc10990b11fb21ee487992cb22222b440558ba5173e04c4089823d03ae1b6483183ed13e908be090804b1b1e00dc0528b2b15a208f41a081c38cc23ab2090c04f045e362c09081c31b0a543c15641c3897614fc025846317c217d415085eb2a1e362421f900110763f6408e9347266e05946b7823d094649ec879822b038504860278d8b1b22012ca878d890242478c41d8fd9266e08f41a082f6855b362474e8180845f013c17f82ad1cf6114c025803706023a3c0678e090a7e10fc43792f326d2084c41e80fd008e4b2c424822f21250c0621f85eb056a258470442ff806e00cc156832b01760bfc227853f06ae004c800886f107a20ec8588fd9222204c409c8301042e113c01b886f0426142c72b843f26d223cc9ab80fd073d0bfe19b80130cca0cdc00982ff0bd6395c21f91e3056a20f41e98e0286570ab423180370bd60cac285844f0a7e4004437883d107620fc10990b11fb21ee4888813915a22e9411e81d724f60a2c1dc83af155639a482591d886af473c11e88fb15a10cae01b833700260d5c195854908a6478c437883d107620fc10990b11fb21ee48888ad1174a04e411e81d705160ebc577432b86560d021abc2ad066e004c74083a908a610fc2f58037136a39c410d8ada866f473c195c23d04b22b42180c6651ca90bfe3328e5e8577012c8f885b921650ab601b931a81eb0bfc07a42a58c2208be23c822e83eb06a4984828a83cb125c82f41b39fb24472090ce9d08c617ac5d385f5054237bc02591e310763f6499b823d0c7218ec2ce87572522458491f89f8823b114c7ec88450a3a4c8a07ac22b0755036676591fd1dc1031e9708120818b00247ed40bf807e12b2037cf5d1f8a1e7202dce59042a39aa028cd8b043639aa019cacb006607d49708059018e016c0288ad9017e04740d992e1018901460fa805b20a6110c01992e1018e39b4028850d023a031472d8e0b044204cc99c90770f7a11e47f293cb1d3501460fa805b04ba02bc028405b81ea00cc0fa92e1018e01bc06c805b018a309474c8ea308fe152c0f240c58922377202dc0c703ea00cc07a806f01b2118c2f5825d017208ac1ca87d9015e2e9c0ec824d1ece043402d80c481b303646c68c251d323a6c23f853d03cb2b3414d8e0a823b3cb42658ecc81eb00cc7368d8d00de423474c406f818e39f4019c1f500664b8402c80c700de2b6405f80f5023a06ce22185eb169d04761e7835681eb2b6405f80f515b20f3a05fc73102b64bdc829827d0aae0ecc5cd87a10f4a16142c48753196e04640d4406f83ea00cc03792e1017d03d64268da6817f004c28683ce80df07d42fa82a10066014623185eb174e02e402c803f020e055485689d103ca47ac013802d017e03d2019c03300de17d415081f5018e047402892e126ba06ca14dc143007e041c80e921727b203048fb817302e20ab434193fd051f0cf416b411d80de00cc2fa82a103ea4b840638051066e047472b830123c5014697084630bd602e411583950fb22e9c0ec824d021a3d9c02d82ba806701bc0fa80c700664b84028828f0076114c9ae83b5267242c441e819b1e2a3934a5093791f1e3e6c1528340851f4d7405c803b08a617d415092e100b200fc08390ad13a207947378e0d0266023483b90b1107a4bcc9bc853b09661294756828f150e44fa028ce7f242a0caa019c0c703ea01bc028845325c20164019829b26ba0ed499c90b1107a0f3c9bc8f9a80674b8443e803326ba0ed41ec94a11f1d0f6622986651142150c77943b59cba0884737403390fa17d4150803304264d7422988a10a863a92028c06f03ea031c0288c6725c20cac19bcecf0cca3cda195d00306550ca64588307907600044ee428d82da2d02037c06f03ea4b84146801280df17d415081f508c617ac05c8ba700de08ac1ca87d903b209347b3810d00b607d497080c705770aec062405b88c617ac5d385af02ee12642ce863300b614e4013842327fe1cb419440c581721564a78406f860e07d402c833680a3016414d4033810e02e40ec84630bd62e9c9708059253207947b38171018a014499a9233061e333401993ff00de1c7c9ca859d29ad0cde14d8d871b1e04bc6b74307818e362215dc22b26d6202c0a98102853700fc08389d1091907d60fa804f0536031c6c58e7b088617ac5a7804f05760bf672c82211cd50aee22193390f82207c118830721e50a6e063804f057616a414d8d8a8577013c74585eb03ea30ac063804f1b16004c73d8e6b08a6086c450853b0cc2037c74b429b814a39ea097c137025d07d6063804f1d16362c746935d1cf5031e21f91fd018e0a6c200805908c6253421b90fd00ba2f942419509234e0e9c97b887f04620bf41288c470576301c0fa897685fb1c6411892ca8537031c02091fd009e0a6c19b8edb1ea632bc65881a705f90cde8fe833718ae199465943378bea0a8404f41a784fa069c2ab87250afa0f642b0429b818e17ac61580ea818f47f4063829b0802017419b81070576) (q (ReplayFast.packedGroup 6 0x12dc0618fb6839f111c8078085240217ac06084cf09a205440218463039e50240c293e912f9080623185eb0b2e39ca0a3c4470bd6021423282b306fa08b45d3814683cb08048004097964a2acc04b8b50836f0214223920108c617ac0db41c3810a111c90084cf09a2118c2f58597174e39cc82f81c30b75073e81b9381061d070e38f8027237d06ee02181510ff9051e10481468297118c2f58ba7010a111c90084c906fa0d043a8863503a21674128869107021c7c3ce86a90b75030e15f814b09a6030c38f847109dd06de8e78597036e073c25341b788c6165c10583fd0de214a20a3c615208e4ffa071c1410a6d02c602181470ff901a6168849d067900a6229804b04e5006623185eb174e02142239201094611f400c802788c616742b181b7094d001e019804f0bea001c5188e8b1852363468b803700d2414c013804b00521cc405880e302624bdc1dd87cb037630b473e41bb976638aa071cb171cb502c63de8fd925ee0eea014c033000e345c02580270176363472d804f1d1601a48298e0b006e39b456f82210f7a3f641dd889f0599009e003804f1d1601a48298e0b1b1a00cc68b80370bea28c456c8e6d0052096c025813301261ef47ec94a5004e0eea034c007009e3a2c23180331b1a30a42fa8a310bd63a6403480e31cfa10fc74e801308f607dc05d88c323b206ec09a80b11c1506ee01980071a2e01a40278e8b01c639f474e847b244a3632071c00700d2396c74c80331a2e038c6c6406980d2001c74c8d8d0066345c01b804f1d16118c61485f5146217ac11581bb1cfa10fc87989b52596128c75186fb1c1604d425e8283231106ee00380331a2e01a41158d8d1d3200dc61485f5146206ec09881351c160ebc0608a0f256a3a6c22e81c303ae0a2c11e824d21ee1f2c3a483d1221a159423c92bf0c2604b41a490ff01b9070e0258c9308da05940e141bb800e36348458e9880d3001c74c8d8d1cda04e40198d17006e013c74584630bd6023402587bd0f821f0c7ec87b91ffa06ec73e911701fa07941dd8e0b00d2379411e870306823a8a0f2c047087e30a42fa8a310946283c8498611081e3a6a0ddc0071d3253146c641a783ae0ebc14541698eca1562014c4630b2e082c8298e4b0bd6415c74e91cf0b52001c12e80af024200a413c88d5014a078a058c4a3156e17ac24086110b561a9c0588ab8823b054c97a4019887e0062058c59d237d00662518257237d001e019804f0bd6001c00c8d8b1a2a02c42d4811d23be39ea08ec04b088602945a78e5905fa38ac85987bd04ce1032058c04f003200cc68a8007002602c473d81eb0026362c56c80511c5642c441e92f30cc20f9c74b40b1809e00cc00c8d150026001c0f580131b162b6402882ba803300cc00c8ce70162473c74e823d1b1200e4229804b121602b43e58fd90e9220ec4b5937a816300cc00c8ce700262f8400385f50542012c05881131b12069c17b411380722caa058c0330032339c2fa82a1000e012c8298d6f236e4cdc6c88027847a047200cc007088617d415080330bd600642d48e9d0052009c68980a50935009e2fa82a1000e006401484630b2e082c2f5905702423a748e785a908861354019804f0c3a00dc01380bb04a223dc0dd859110d6216411883170e622d3c47f822f1cad00a62cb8463041617ac82b8121003e0ff45d38443179643cc965871903ca4b22013d1cf047a3a742d4905315b2029473480691c0d00660038033002600640b49053006633ec5de85f505422b646888133004e344c08986231a364d940484027806617d4150905319f62b64688813325ce48243de85651fca00a468d4019800e006401380b0854b4d1c70140b18026118c2f58ba70cca395c00985f50542069c1e740278162001a00cc463088617d415080330bd62b645d380b1055a084c5e592cb21e61cac38c9215022615d491f82a52176120c013801909c611dc1f7905714bd0ab623185eb174e00cc2fa82a1002638ac3de90b11fb220f4156811325e619841f393331d690ab605880330bea0a848298e0715a24d1c11e811d1d0102c623184430bd60f2c0588213259643cc39585650b0a26842ae881b0c723f6460f40b18576004a004c123001202c2152c463088617ac90091bd0afa42ea089cad90bd60b342608029023a009c00f857d0aea4efc089422f8cce0e82089c1130e3250e20d3c27d0afa15d485d95090032069a0fad3471c4904862f58ba708860acc164932f04f9047601482cd003e009c26084630bd62e9c221927b0c721d5c2ce81130e5615f435a841109fe148487e4029859a00a400f802708c617ac5d384430c221cac38c8eb902271304348849721fa11dc2418410800f00cc089804f1a2a118c68c8ce70242344c0038d1b23c612ec29f843f177a17d415085eb107a20ec424811d02da33ec25182a52109001e21f85eb056a33ec2a48453026a12f4979883d21622f04048800706b1070e2b292bf22750486673803b26363462089c04f02423a346c780370226070c72e86650026473c11e8ad10f961f3485887b91c5609b45d241c39d4a013c746803303ea39fc117804f1d1a3a740e18012845f17ac21f8453006e26d4737821b05f507d6752804b006e118c2f580a5057616a4595821315a223cc9a3823d02ca383493d86390b3e07d43ff80fe83eb) (ReplayFast.packedGroup 6 0x3a2c0d190f11c15015e745928f1d31012618082ad00ae01248838dd880932fbc5f683ff097614f43238de122d2118c42e859706f2124c0248dad0c6a117411e873f01410c0617f82ad1a2e3a2c6c689b722010bfe8398d8d00af0ba4156405580ae01544b842fd880a0bf48dc82ff203e1124494841f0b7e4c9217fc041129a0f7c20f912513d10bf602c84051f8a171c4c3932485ef4f4c08391b885df442c7a742c189420b047f542e988ba0012172c2251b190b86a388efe85b74c6c8f18453060d0b4e2298004855b0ab472f4027804e0b92166c10716790b2e21e8d9b0d4a0ecc66d8022855b0ab475842c98f9e51f2163c3ff0b2e118c61b8e30858b012c17442b5802a3b7a156c65f1d3505a60ac933c82c7065491c84ea81eb165c1bc83ff00ba129a028c60907ae060a007c00f04161d94003866704d2193c00a8dbb1dc9003e327866104160ab43308051001e082c003866102c6084c00a91a10a8e03d48fe8d21089e4e62028c20b00a20ab40b442b3843621ba028c20b087e1d940038857001e0144156d1df0025014600a91a10eca058c8be85790bde184c8bf873727a21a9c0288b7082c700548d085471e3237e47b58f990e06469c25d8139231200dc6b340f59b763752007c007001e082c21f8765000e08ac42b81630efe1dd42ac83af0a8e1d945c680f51761058e3b285470ab20ebc105843f0eca001c1158857171a058c5c780f58ed606b407a42ab800e3a1a152ce41097e38fa14fc0151a4d09c600a8eca84170a7c328820b04e2396a14fc28504e3001c105864f04e10a7698d8ef884e3199c732420b9776082c1388d8c850705940b6835e84e3001c141820b84e231e4003820b053a3a82138ce7d0417082c2d480a504e1003e3b287311856056c11583af28021bbc8e6800e853b19240094285800e3a82141c64f1b2d09f601d938884f34d1c42d930a84e3001c3278e8684d309a41388eeb0ca23e12139cf331bc64a2c7c6420b800e19843278df9014a3d1a08bc1171b6e082a138c6490cc63bba134c667079e193c7834263883e364a0c9c6f50325096e8c9942484af02242264077827e01da0b1c77f02c5094620282aa814f1b24053424f88c216ba125c44506e108c649193e680470ffc011422f80ae0b82116c3d7049508562a48412841f0b4c16782510391082e1338ac881e303c40bd42099b3e0fcc76e42019ba2029479041f38a863b420f5d3cf0f39073e1d7836507161bcc1d781f2837709b41318ab0836f012c08993468337066c0db8333064e2b4a0dbcabd063a2afa0cdca93151e0c6c54a4197832e09a41338b26832f2c8c1388b34832740dc9c0899682c71da43be8b9082971b249f0412986aa46b43ce412182422dfc5c4412182420cc41928b8082432de418f8b7a82334ca408c852b03a1042e0e882510c75025e736948d0216376202dd1bf0251013e1278179072500ce3a885550f45006657f8b19096a2c7a007c98d11ca25543bb8b94800f001c007804f1d15001e00380850bd6118c00c805b0066165c1059057012e0482019c007041a003c01980070032016c23d81f70bd6083c04282cd088e4804736814b1a02352c694816d03c242745a4823f16aa41a41c681190679052e00c85eb08c6001c02d814b13aa45e40c9414b801e00cc003801900b60214166847b1cb639f474d80b1807208fc061405b84ba02bc0a54019800e0214223920100323a7425c800f006602c411690f32596016c2b286fb1a9234ec8ff8131028f11fc14b40b1836e118c2f5859720ae02142239201099a066c04bc2c716d1016e0078007010a111c90080191d3a12e411692cb0df647fc0988e99291e39f200cc007041a003c02d8e5b1d3239b4019847b03ee001c04284472402006470581371c1639b40f08215060a025a00cc00f0066016c23d81f70162001c0718213010a111c90084cd001e39b400c829d053e0b1416389c1047e547c65e8251009211741398b5506322d4a00cc019000d030e025845d174a1f2405640b1839e001a02dc007041a001c12e80af010a111c231822d25960afc8799201028e02c48d084ae801f001c042804f0bd6030c1668163032e3a3c73591151cb206ec704805b001d06ee061809d000d058e003808501860b342fa82a1088e17ac23192010986058c1008ba7059609f20b1c007041a17ac01980070186021410785f50542052c16681631a3633ec6878d11042a003a0b1c007010a17ac061820f0bea0a840a5846313aa004c16681810bea0a8472f82a50096044c0b1414b810a111c9008463059a17ac11692cb174e2f2c7e3859d1ce5030e003820d0bea0a840038447010a00cc02785eb01863a346108d151cd606ec0a58e5903863a3c23282db06fa0acc70484c920be08fc18285bb050a0bbc38f8e968387012c2298843200106ee02780c3000e004c0f5814b9d1a17d41508447045a051c9658e8f0df612ec29f9001107a212495791fe818717d41508007088e030c16d8147036e001c06185f50542051c00985f50542052c1e740c3800e0214223920108c617d415085eb0186165c1008ba70416066c11690f325963ed43c585cf016e0a4a0cdc1c3036d030e00381bb000e004c116819b000e08b406180130bea0a8400c86651caa397c17c8e028187001c04284472402118c0218151039e))))) (q (q (q (ReplayFast.packedGroup 6 0x183c0b68847238200620a4c6451c5102fe083815307660ccc0c68059017e052491b842b13d1035600a8edd18ae14fc32b8ee1080a035470e81350c1e1ef442380910c0a501206ac153020e021c06082c1256a425c11790d121da0dda066c0cd01aa3b3c0a783831c35053e057829b26ed035632b827d02f5033600a844f1d9645d476e40c3801a396a047c319084e0352013c41f08561a92011c00d1cce0ab4011808f0186009c72a80cd029e087400a8d9f0aae150c32b8da707fe38420a7c557043e035c0a783ff0476150c5b7414f843e113c2a18657273234ba06bc21f002a0b1469340cd9b3a349410f82c4811f009c0618e55015e0054066843d011e367c2a18437129a120c244821d002a367c5f185570c8a36ac84082371365023e91a808e81ab4b6420080410632035c217855d13d1023e00a8e5521e2023a066c027002a3b2c32b8ed325c24dda013c0c31d9a368472a802721e2387a061c0cd029e03546d18d9d018600546cf83ff0976113c05d930f107a238493040c3802a030c6cf40d5819a06cc10f8e5501aa0b1469541b3829e03342d48e55002a035476e817b8c8a045a0a7c0cd2822395406a946a819b368410f8e551dce12ec29e8300804700341568023019a3612069d1d71ae1023e0138e1c80470ab4006845d1b42087c01d8e670046155c72a9339004e42c470f8145011e34a405d9064811f368410f93390f7a023c4488eeb25c253ac777408f904a442c76d4023801a0ab406980231caa023c3228657022e507406ac21f01a9045e77a92e11df1035625d853f0601034e156800d004603346d1950f19d1033610f94a081874b841a9408f802a39541048d9f1dba00ec1794023877a39547738da1097604e401d821f08ba22fc049400d80460034742865f011d02c664a86ab088a1a9426283b30e52155c0ac8753062a0d9c06a82f503521b6c0bd932d05a241a2047c00d004639f2017c15b0aae1ca41d981ab01da1e841c8817a804f4d8c3de8f02801b023c1728339055a113c0068d6b036624ea006c08f055a00341728339005e194c2ab8159088a021405880151986113c7498d1f007225249bd83d108f2159448e92dd21d24ae428184c3268a030c0eb8c8d004e3af2061cc93018605b411e8dad1ca500be156800d011e0b9419c80b1005e35ac6ff804b054e4cca017c557017600546618e93066e056c64a8729076601cc08b83090cf2053c07681af0da646440439219083e0b5c06683fd01a600ba19bc95f0476150c56240b1866e02c41acc6651ac90ce604782ad05ca00340c0865306724b8475e4339a18e00546e98c1d29410ba619c92dc85cb197c0474001800246da08bc15b0aae0ecc0d580ed035e05ec53a9227022d023e0478e9e83871154931408f801a023c1568d17009611741de85e31fe649e4181922b1c1501562ab90df00aa42b2047c1c3011e4b84a2c408f801a431c1568d8d218e00ec172808f0f7a20948858e8a83870ab422e800d218e19640028ddc801b008c156800d05d2070a0e3c1c71c55070e7978f3906b2070c69e43599e5e00541abcf23065319947a292e1274d0ba600682e91d510c9e0008ff485d30ab4174844f06524002174c00d1d3d0a9623f91872215003632f800c850f195c79b421988c650ea006c2e90046003469d8f2924460ab2006c21905d20ab422e8d49009600348828ff309720a1c1524219855a0ef422e84bb0bc6086411f915300163b12164c3f516be0b22174c00d00460ab41748f290cb24ddc79692e11e3614f425d803d020e413c56e8165203a38ca177c6590c8e3dcc9708f7685d30ba400680b305dd03e62018449272a48dc07c42ef80b252dc02b42e99d323a2c156845504a7014c01585f9040f014c22a910b0056479420d400d8cbe00341568253044a0ba400682ad26721ef441282ef040e0ba60068023055a36f478d8455000908b623984750259003632f822d00460ab4174832725c250c417293390f7a521c25d845d001a3a82193d42d004608b4174836b05ca1eb2174c24525c24d4a122c6591e5908b615682e9045a33b2011c245064e008c1a0c0151d250b165fa8e2a848b09140248245064e008c16283ff126e0b1c1aa42c5855a008c1938543089e19946b293a908d109161229235048a441c1a04245848a0b14011832725c20d563298ebc86671e8c8cc839103510b161228023064e0ab484f83eb08020164227853f0cca467c02e90fd09264484728816d026a146c7f288530f7a1f5c9864245864e0ccc6ca8023064e0ab422782c5048a355a162c2c51a3d0d061998023064e0ab422786651bee09146b24337a36649546b243338046150c15643319a8e39e468683bf28350cae1ea879a8633100402c804106310c9e32f8022864b0de43ae402380463a7a18fc55702b60ecc0398c95276a06ba18dc1f7155d08b6025822c860304e418040498166012218cc60b083e0fdc4f487cf005e0c6423782ff1fd90c667dd83a4862f3d3c0ee8e3a86033ffc0ae40738aae1ca403942ff8cf63a42129cdcb00a608b67628dd8818f00146ec40238046015e32c8012809311044a692d9018e08b2011c2ad05fe0124220805707fe21c449b82c7060205642418647198e33147c685570046094c87343019aa2488ca4340a1897614f438384e480af0bfc1568d1700ae) (ReplayFast.packedGroup 6 0x20c2018c0b1010247f400380311efe19347bd40318162020407b8007020e037c8fe80d70062020e7b98ff71e9d00c6003810701be00c404140df887e47f4200894d25b246e402c84870aea3efc1fd8b2d05a20e9a041c4bb23fa19347a98e4300a605b409a80cf0006020a05fcff71c8500c6083843f008247f40039217279e037c8bb92d9237202fc01840dfa7b2121c24783630a7a12ec21f91fd000e119c3268cc123da128c30a821301bd03de0038f8d1eee12ec29e80071eee085c6628cc701be03dc72387bd2289037e21f93d908f2123c24392cd23da04e4736872706160fe2040c0b101be055c1178e67180e36845f1808105da368a040cda50976150c6ce8081051a35c2040c107007e2f8c603808102ca05cc0b8904f03e22cf46cf414f892a10540a7422f81be02c41178007286d08be06f8d8c82af037c058800702ae3684104cda70c9636aa0abc0df04120c4406f82090162001c83a874702ae08bc2a18469107a1d24392855702aa5274a0a92a882af037c10480b1000e055c117c6531be5055e05880df0412001c3298deb1682055c0b68d808413037c05880071bc205a63268ddc829f0efc25d9319104e214c1f286250a31052600a944881bf02c42fa81490542053c0b48e670aae0f1400380df036505a60a480b1000e17d4150814f041205a4329820f9e9a32b417641698162001c0b4845303ea194c7d54209829202c40a7800702f602c40b482090aae037e22980de8413001c7d3864b1f5507d62ab80de82d302c42278543294211a4109883d1fba1cc43928f0e829f0524058800702d2399c0a78f011da24d9c779414f9cae150c01d844f116252842348213107a1d241da814f134107ce780864b1df906ce769864b1dad05a60a480b1000e05a40d981091e8106ce01d865326363e4a0b4c1490162001c0b4832282f7194c1ba4169a94605220abc08102ca194c3328b411f31052605881491cb5053e2b2936a82930a14084c24308be17a410b82a918fa1f2c19340f980760a7207bce471eee183c7bf40d7800e4782066c64d1f0d030e0b68e1e8163003400c8e62811f4d24713407f8032003473382ad00fe030c77685430aae36a4227808f1a6211a441e883b21623f6488881311b5234c401b8eed22e623cc05d90d8811f36a404792351da9023e2a1844f116a528423c8c95153d01fe00c800d1dda399c1568ef70162030c29f8da9089e01fc6988037073501fe03f83831c4d01fe02c8401008e041c03f8f95027e030490b91f705e20abc04792e105fa02fa061ceed002a3b8a058ceed1dee36a422791751da901263e8824923f1006600c800d015e399c1568e5b0186033402480b128a20cfc227854308d220ec7ec9347029102c606b804500921104042846301ee155c107816907661ca464a807324b61e8424480b1174103de231844f18ca150c025846910763f649a388f3015a38840b2823d028203049369409086a133c31c863b1b5a16742cf85a3205243fc8fb404981ae01246958557009205a416580f681af035c14f844f002a3b742a1846910763f649a3833f1c39035e22780b3218e3fec46687611dba04c47108e55077e20ba066c2ad001a00647338e5b0186033407c80d707fe24dc16381018c8a399206bce5b2326396c066865708c6400441d8fd9107a2124022844f015e07d463880e30282012c47980ad02ca08f49369409086a035c31c863b020204242ce859f0b460b5a07cc049289a012407b83ff058e24da07bc6571a5d033672d80cd01db113c987883b1fb220f43f68849002a14fc022934711e638740b281512812038c181821301ae03f4972917281af030406d921708f20d1c0508e54819b396c00a90731a4d030e156800d1cce006472d80c3019a035c76781f31a4a113c234883b1fb24d1c47994571c35035e72d80cd1a1e396c2279331089e00e432b83bd107a1d249bd847901ae155c17440d798c6317c08240cda8e6028e6929001107a20ec41f87ed1fb21ee40a88043268e23cc70d816524da4074a04842301fa0c0c051911704264b92061c2ad001a006472d90c70186055c901841f01ae03e4a3584210976113c1de836b08fe033206bce5d089e035c76585e300a600aa06bc44f04a63962066c5e31065030e01181d50806006e0598151020e006a017d41f1b3d008e00a8e58803300346c280cd0032008c00680af1cce030c0398c950d561ca41d985570f42248c0ad80bb005e0c7c0d580ed06120c2c91586d3090a1d8c8c89219196e40a2061c0cd0032030c1568023001a035c227814f01ee34aa0a7c0af017614fc227814f006e05ec1ff933310de238441e85fb263105ee01b853f089e4ccc437883b107e3f643dc865718de31ac12f414f808e054c5df86571a5e0ffc3228d3308c60de42cb805d0592415c87f40d79cba14fc227827d1a4a00dc464886e819b030c00680cd00320ab4061800d01ad03de2a180372641006615680c30046003473380f70032507a07bc2ad001a399c01180c30032033600a8d9e803302bc00c855707661ca43d08923004e01cc64a80cd0d56056c01f810703520e4406a900501ee112206ad3cf0db6485c48440cd992a005423c844f09164bc47654019819a00648d280af01a9006606680af0766041c0a980d5011e4b8417e8333031a02fca288149026a)) (q (ReplayFast.packedGroup 6 0x6a40bc817702ca336c1518a0f0cbe031400a8dd31c7a04d42298549017e09bc59c40c580b2118420091b9200a0fdc2958b10817f04d44a280030189025e0128015012e197c0664097804a032401880970cbe15541d98cdb017e041c0a981a902f20a8c0bb8461200a031c3949123233d031e2aa8cdb020e06a40bc82a302ee118480283ea817f005405f409780620324012809709aa041c2aa8153076606a40bc817702ca336c151810b08c201c4063410b802a2d0479140df88a63f6a064c0c9004a025c00a80cd9ede19947d792e12699032601280310192059c00a80cd012e330c7af8cd7032251d2066c025002a025c06f8e7520064eb2064c02504d60324012826b004a025c00a80cd01bf4f146e940cd802a08849cd83568193009400a8031012e330c05f93c50442005405f832900b211840a58555020e3aa426081552476243c23c949d01ba040c9e48c89018f4014019919e817f3d7c0f886531ed9025e32f802481271554059810702a206bc1d98092804b009456580971d45026e1df84592835025e0188555004a02cc0f18025012702cc01e81510135009601880c7004a399c6038c5d0aaa024c97b844323021c9492d809723fa1224241929d235615d491f82310e9a0caa04bce6d000e3bbc124813c8127024c773843f23fa001c0838a0f1c3e12f404b8edb08c227a496c91b90aea3efa04bd1fd1dd6001c77789512739024e76680931dcd020e201844901064e52049cda1045e422a03ac5950b8e04a2012c0251b1901ce23089e905ee4b62012c0c7006201cc098802525ee1304736874302ad009603980c7006200947bc813501bd009604b81310aaa1c9c1d987a10f4a1d343aa802523fa081405f4025812e1c9c2aa83b30f421d543d281310f6619e4012807188c200fc08381a902ee40149e780dd0d564092012c7270aaa0ecc3d087550f4a04c43d98679000e01d488c84cd02ea053c9c2802d0192527c12a849f021a01c4012930504c616fc9c9407589f63a62039c0c7000e00c403980751f1a024c8fe80cc8127001c139407589820e3a039c0c7000e01cc0848f8c80e700c403980c70e4e15541d987a10eaa1d343d28007020e283c0a9816903520594295852d00ea024c8fe80bfa79e2d0a03ac05907ee0ff403a93b3032d024e05f87bd1fb230ec04940bfa5ce39f2049cf771eae47ec79840838932125c2ca859b12e204943f14073806239b40638007020e283c04991fd087e01cc23089e923724f4c96c40739cda001c05f810b0106117c11080728217001c51f8f56817f38ec05f8e468127001c04981091e61024e110810b0076024c3e287af000e273c9cd8f768217283c003810a825325c43aa8128845f04d427a40c7818e396a102c55502ea041ca4f41638e0e0efc25e92890f52209c42381628323041c0fd40c78062031c0c88de2812f283c04b41919bbe50c46ef942f032107ee970875100b2155420091b921fa0174588849912e106460c88dde83c70ecc0b44191a862283c6bc8dcb08b2014c0f882e71bb1055e09980df941e3922063c0c71f16191c7c680df25c219647c340c7818e055c0848f8882af031ca2c407d80fa11220a7c175028606aa085c1091c8d031e74f81570062031c08583b322461ca4177410b9cda00c40ab80c7044a21f40a7810b0f8a02447818097246a38ca085c1570062031c736814f00b21d4423287af0322010420089e921fa1674177887f087a2c3408583db087217cc2a280a6832300c443e81e2829f4b84112803110fa053c09988911c85053e11293390f7a3f543e287af25c200c443e920b1ee6064472140c7829e0ecc8918729018d053e0fd8e6d044a053c04841fb90fa025c0f8c03f0409053e3de8fd50f8a1ebc112887d029e3d3c71d8191903205945ec4157806221f43a8855502ae4b840c883b30066448c58887230b1246e40f88e4526de3cba0f8c225273609120c8c03102ae4b8402c84d510fa1d442aa833508ca39b404b82210322330c722908b1e5e100487e849900ba25c411b819316220c145b641919cda1c1c11084d5006221f404b815725c202443e287c30f5e3ff411b81f103f613cc0f18401160a2cc40c88ac083c7078c82241fb8cb2390a0f8c47f24162004275415790fa055c7aa940f1c89055e43e822502ae0ecc89186fb25ae38ec25e813501221f0c7fe84f309d611e40838153287a2c020b4c1071905055e11284d510fa39b404b81571c7602443e287af062e08fc76c415789aa21f404b8225029f1d442aa845920de02440b287bd05322202063cf751dce3d3c22c80c681bf399c7c58f5925ae378a040d07f021500c60588acb006101ce2f4824103f500c60588073006202048fe8007041247f406bc6530cca37e2039c031010202c40038de11b4247f40b44031810202c401880d70bea0a8400a910f020e122c91a81550642037416186c3196a01cc93b40d78162020401880d7000e041c06f82b501620204003810701be218c01880d723fa053c0ab864b1dc9055e00a8030829f3c1c77a8ee101ef150c0a740d7a3fa001c08380df0cca00543298f6a806302c40408031221e041c24592352a2e05542be809f01ba0b0c3618ccb00e60aba018c0b1010200c47748ee7097614f477480071dde116c8fe8eeb020e037c76d83bf092a1634413882b0c42) (q (ReplayFast.packedGroup 6 0x16c2158be480d704fc06080e108f210fc50783d700ee05cc03582b7086a184437d81e51a3501ae216806a80ef04fc06080e107ae123c21f8a0f008e187426a9113024e10ac21a84d1232e03fc308807705ba45fc15e848d0db6067c3d140ff818204fc0939113086a10ac308807705ba46ec92e40e1808e27e4a10927701c1025e05f809681971354115921d0195035e21f857d01ad03462a48990819710fc02680d101964a4206bd1ed0945025e062841d012e365c06b80ff1b2d0526871886e81ff00dc0258453015e3af4625854923c621bc9b4883d1076011c10980fd21623f6442791110156385409c8165242e39dc07f913b069249049c1411b9cf2003c73840978096114c003811b029e025c109814923c620f441d883f21623f643dc911121ee320409c823d03ae52d473a41498096114c26a854923c64da441e883b01fa42c47ec884f222202ac098813902ca05fc73a8559075e06a2085c1490215053e06b811a827b178c10f90d718fa1ef411e8fd924360cb208dc007083a046c6ca8015015e195c6c580130217118c1ff8be5021504a66fa93471b05046e00380150096114c20e80af0252374c0a48df723c620ec7ec9337015608f40b2832d023504a600a804b08a610740578657027a05248f1865b1076375c7ec8128829311941ff8e310b2e2f9424c849706f218d482b87571f72439c2eb413d8096114c8f1883b0cb63f646fd8129a66e04960558117847a0594196410d859e0c52085c3ff1d5e0c9207cc2270601035e2298037043e2b6a053c3ff10e215cc49b8441010a38c4163837d014d031668980bf01ae031206cd0370c69035e06c80d70a160d8422980c71c0e033473440d781ae005473d40d781ae036674380071d09035e2fa84d5016e3a1c740853f0bc6031c73487070cae004c98e88ef12021ce43c489732529033610e81dc818f02dc9c540c59b12344c05f82ab05b2025a05fc25921f1025e8018e2a81271d94058408382b61304482855308ca388c38e407d802a373203ac48b2939002625f816d001101ce2a18f4080e3005478e4027807e0b32012c027000e00943b2807123fa09a2038c02704160092018c65b0caa3baa017c0151b15009e0178e63004e196c012402f804e199c01240279cb63a7c32e8025804e41cc0178027004a02cc8638e67006201648078f95088e100c733865f292500c600a84531e4e3d8c98d8307261d00be0138acb0062024c013c0250062009c003802f1cce01c48fe8fb080e3399c00380710ca63802038ce67000e01c497b84c10aa63c3c3298f4d079a243a038ce670ca63e849ae8f4c805f00940188027000e01c403983cb005e0054772864b01b101c60178025004e17d41508007006201c403e820900ea2bdc0d9407580ea11443258ed322ea3bd203ac0f91dad01c600a8d9f1d96114c01d8af7029100be0188027000e01c40178073887e01ca017c025004e001c038801523fa00ba038c031004a009c2fa82a1000e01c403e807501ad01f602c846102961554041407580e2016401884610296009401385f50542001c01f810700fa100c2248b3d11064e5424c849703d201d47e4407d8ca605ec229803b15ee19944588f9880e3009400a8027000e50d40128031004e001c2298653002a3c9401d88b115ee3d82017c6530cca3daa013c0250062041c04b8e67180e009c0b3802f1dee319400a8edd00b2118420089e9237207ec1fb93d309324b64211923b200a51aa017c0250062009c04b8e670aaa301c083802f02a60ecc0d48cdb02ee05e400a80711dc611840fd9005284901c608385550766054c0d4817902ee059466d8c07141e031400a8e1d1b3e114c10f80be805f009c04b8c071cce00c45078107007e00940e5802f1b5231dc7138015097a3b8c230840113d246e40fd93d30a920f7c23c8a9f259900be04b8031004a009c7338a0f0396041c00a802f002a3954603821f01221f0c7fe864500e20164230814b03f60e147144071870a3872013c031012e399c2aa8c07020e009403e81530766336c0d4817702f2005403880c71dee3b8c3948027200a448c12d40c7820e15540a983b3035205e40bb8cdb019a301c230900503a901c6083855502a60ecc0d4816500e22d0476a407189aa041c2aa8153076606a40bc817702ca336c60380c708c201c480280332325031e00a8b411d9501f604b8c071cce00c45078107004a3954063807d1b523b5477b8c771c4e005422984c102aa04cc77192e708c21f04858923b103e20f4886846908f212cc258810301ba2c0c80293ce80fb031c0188097004a399c00a802f043e033402c84610296301c0858ecf098248ec32b807d1da5042e229805908c2052c2aa8c07020e00fc32b890f0f5a22843228479096215942598117293a4f2c8b084c102aa1c5439084252476040c06e80db0d2240149e7802d0ac613e41f78b0a819b005476e81f1289d031e04b8025018e36a49ae8ed4818f025c0188025141e072c0638d9d1ae2032623f83c8818f395410f80910f863ff42a4939b032a386a04bc0250062032404b80c7002a197c7b780590ca619947d9885d1f5d031e0b381530546041c2aa83b319b606a40bb8179002a031c06680c51ebd033600a81070aaa054c1d981a902f205dc66d8167054603141698dcc818f041c2aa81530766) (ReplayFast.packedGroup 6 0x384a03bc657015e01da0a7c1d5024d045e2298ad1022e440a093c0071d5103fe02880ff1b11048632b8de681ff03fc017411b802a373c2a192f310763f64881934702ca4d246bb40ff815e042c00380ed83aa365202dc05b1afa40646f740738e4a03b2028c0511d0e05ac057801900a239fc6c4811b188a02bc0398f4b0416083a039c453195616a401b80ff1e8201cc0a4933281ff154c10f8453006e38ac32d8f4d0772055407f411b9cfe52ec0aa80df04163a22072d2150bd2536206fc55717ee0ee466d40bd887a08ac398815b0179016e2a18dee80a30064028805b02ce035600a8e8c80b7006402881671d56016c0b58dbb1d51016e0b380a280a30064028805b002a191474a405b80b602fe00a8e8e80b7005474a802f00b6114c32780d50c9e02fc0b540d5802a037c7b740bf802a098474b405b802a3d6c00a8f611d4e4cca028c019015e014405f80a300b6191432b91071f49016e229805b075e056c2a180d480b700dc2fa845301be016c3b340df806e4ccc2a180e4817f028c3228657220e37e2051c6451d55016e11382fa80a3016c02880a301be046c88380be81ab00dc4378469042620ec41f8fd90f722b4426d80d4817f00dc22980bf10de11a4109883b107e3f643dc8ad1174a08f40d3411b852a37f206fc0a30242441c01b8453017e21bc109811a814708ac61593ef085a037c0b0867680a3114c0288f9d0c9e028c7cf411b824e11a2051cde9006e3e44051933301cb21bc109812680a336ec115845301ca014423440e5845614ec4ae83af0e4e1e943d093cf039d014602881270249016e02d811b01ca441c73a803708a60acc05fc0bf0c96150c7d44127907e1ee441d8fd9006e2b445d2823d03ae0ee414540e59b76114c092803701ca0eb439280e5087a184c108861727fe037c2838131103904966a180128237046c090cdfd0c96441c6fb411b9b7604360b58d9681db0ee42ab87a10f4a465c9e4812081bf037c94e400f801e192c7e7400f9bde003c6fd405b88a6016c0768e7480b736ec6c7810d00b638aa086c7bd1fb22b44086864b1d5504361248f9881ff1f043dc87bd1fb2012c5d6911680a337ac3258de6803b10fc862848b221e14cc0c18051003a043207ad1970e1a1c9c1b440ed9f3a37a401b951281cb14ec39280e5235619e494e93c281c7122c0aa910f202a0384874857d0aea42ec010814a81bf0f5c5f240d580962eb49b440d1891606c202dc21b00b502fe2a18fa28157150c6f840a38a863e4204bc54312cd016e2058f168033006402d80971a4a001c6988bbf015e005469384630146196c32b8e671a5e1d442cb83790c69028e0268d30812f016c00c8d330866016c00c8d25002a349c6998dbb0c9634ba00cc01900b6028c138809708a6001c00a8ee3009603b48f18edf10763f6405680ab047a059432d832d1ccd025e00c805b012d028e02d801908a6005462a8c531b3e025c0038ee3006e15248f1886f107620fc32b90ce812f005405f8ee48033016c00c91e3107a42c4025845310763f6404b800701a23b54055816501463b4406a8597070d035602d800701be3b52068c1c71b39025e02d84530096478c41d8fd906f5006602d801901aa02bc053809701a2037e02584531e12478c41d8fd9024a02b2068c097000e013204bc0071cc5013632d80b08033016c22980d508820214057804d012e096c1ff8871126e15cc23c801908c22f941ce8e29097a034409b89d32522395473382bf0e9a0ecc0ef401981be38a47858f01268e1f2c4248b630031037e72f853f01be191471340df84f202c204bc05b009a0354071825b07fe24dc12d8871015e0e7463d83450465013606a80450882021475d817d1caa025c06f84bd026e0be40f98461009a07fc7338555062605441828549166d037e714864b1c49025e06a8ebb012e283c0f94097812e400206ac0bb01ea035400380ff024e00dc003804b029e046c32b81570b2e380c09a80df0cb605948a38e6682af2584712414f800e035c77f4127800e03fc23180af1b4a2f8c229804b0a92478c41d8fd9015a08f409383ff1c62165c1bc8ae10a4218fa093c007282236a207fc0ff006e142c02580cf01ae389a07fc50b01fd046e4b08e2681eb02bc06a800708c6046c5078c6901ea0b8208dc0070a16035c73140ff9b52035e32d807e81ab114c2a48469012f20ec7ec90cb1cc9016e04b805b0131004609a84bd0021031668380cd1a6d026600a8d1480b7025c02d80c4802317a410d83050022026203bc10b0025016e057805b00ee348408580cb83aa347a048c65719e501de0038d2080b7016c8d08076810f39c46af81dd1a0901de3228d1e80b7016c0b58dbb0ef2347a035c22b0e4e07ac1b6405b815e016ca63843f176e11446dd8cf323c620f441d806b08c2032c0438fe319ca33e468e85e90d9a22cc944406b99e23f6412491a32461016e322805b1a3e01ac26a82571b761144311864b012234dc68392b10f7901ae2288ceb19ca4a9c8f1405b9a3e04fc0608a0f008e187421f8dbb01c2123c243806b07ba15d4673805b02e2127406b8077031a061406a8b0680ef04fc507807701fd035e5f280d680ef05cc023813f018203842478a0f085604b48cb887900ed03fe26a93f50ab2046c09c8a9c80ef0ee4a66879d0312035202dc0c12226)))) (q (q (ReplayFast.packedGroup 6 0x1e48588d5928d23582042c051003a006400380850133339403c8d0a810b001c042809900ef33dc01d8076813301e40648cee810b07e409a813719d502060528cf280ef08546ac405b88fe152425e83bd0e0e04dc6b985f709d90146687801d8032014402d801d00ee399c040804d1dfe012c2a392f3252620f441f816d0e921ee404c8e2681030064028805b003a01dc06b84531cce36a463a8c731dfe151c97988a1107620fc7ec87b9079e097a00ec085015e154c040835d0032014405d80850aa601dc73380390a9e00740aa90d922e5020602880771cce016c4e940778eca014402d808500ee02c422284e9287d01de3b2805100b602c400c805b00a202ec04280af00ee11e4051819908de13042ab84651c461d4440c887f01561c8404040ab88de21f43a8846522461e6c1db86ab20fe0462051d37b067641dc09880a280ef014404280bb015e01f403b408f88ca125c2cb90b680fb20640bb8557066a1d4443f84652796055421281d121fe51ea03bc051010a016ca5580bb06761c5464a8e550982155c9e58155141e107c91d90a704762a7c0cd8ac3158a2a3c3ca84b114b5016e028801900b60144042807d000e02bc0ac855701de01da03ec051011e021400c83cb0156001c03e84430aae1c940fa925b01a63692055c20b1ccd023e047801900a20214260815921721d0c23c84531cce4dec40f8202811f0214028801925ee39542608443000e4f2c0aa8a0f08f21d0c733864f1b5638a40999076810b01440658e5c80b7016c733407d88a2113c780405b8796082a028c07d167e0142011c44502b2241485c8553098202142328e2305c6008c1d1405180fa00640478051014a016c0db811f000e114c02581132206059432593491c29016e052811f000e192c7594051811e01f400c80af00a2001c07f80ab000e003c22185570e4a496c325805a81570f2c10580ab1bea00740b2816d2692360a055c15501bd014600c807d011e0144055865700b6515c00e4051811e114c03e80e3023601f400c80af015603fc082859708c6014400e823d02ca38640e48dad0c6e10e421a85f30ffe04ac087853b25e620ec7ec865b0251043e0aa810f0a0104162ab83b919b642d42318051047a38646d6888b087210d40aa810f037903fe6f982830039038e32280ab9be202ac949816502da35fa047c07d0032023c05282bb0b52047c57b800725ee086c088408f81c600640478d95000e365a00ec45325264d6c00e910281c7006401c84530cae1914045807d0796038c6fc836b07a2196c40d82811fb2493440c40e3811602bc32d85531b2e0dcc6cc405f8b2e017c256409788ca2e9c04b863881c3109420f8ba70b2e386404bc635049a09dc87f81af0a4e069203ec01900724c6c04b807d0032001c05b929502a2028c754803907a2114c00a836b1d1a386411e80508147114c01c881f0e9220fc9a590648133010c53640978032543c03e80a317763aa203ec0190132001c08f801900fa543c04c8007003200e45f98bf11bd2195c04b810525e501f603e80cbaa1e006203ec099000e006403e8de908a6195c6f3859700a208f47e5837e8133006404c950f1d55026600c808f88a20924028c04b015a4a940258039121602b400ec4b328661f2a00cc01d0032343a011c445010a0ae42f8846302b242e42a989050ade0b8c24b81988033007472b801d0032014400384530046059c77f933310763f64881934702ca023a011c023015e075400fc43d10ba38c41ff8017003e1b241ed9089058d014600e8019002a014403bc16b1cc901468838e588033006472e801d803a0144689401d80a2026400e80af0032014480980ff1ab219146ab8ebb2995007602880af003a042c00380ca803b02bc0288019003a01da05ec2271a21007608b910721e2055405e80e101c60ebc1158731003a4d02071c16721e2114c071853b08d220ec6888cfb26c6346a070d49b1ad102f60b38155221e122c5db8cf5017a15f42ba80e121761f3c9064117a20e024432b846a80ef01dc07fc0071aae042c32b8d5480ef01dc6ab8d591b76532a03bc6451ab1014600c805101fe01dc08b8043200e01c208bc0af0382035203bc01900a203fc03b8b3f1cfd01de03b9013024d03fe0288019083a03fc125929481ff2cfc2144083808602dc8a540518032014407f8117029e005400380af01063c8c09e8657040104f622980151932325c01b85a9027a3c7c9998543029104f60038f230aa60dcc32d8f268107006402880ff022e053c00380af1d0a020c0ab821f0096114c01b813d006e195c437854f0501020e0418157843e38ac858883d2666114c71587bd1fb2440c0b290b1107a196c23488d91e8614ec07e83b92141020e260855308c6388c43f8597049e3ee42298007245e38ac3de8fd915a2440c11e81651c3236b486685f1092e020c2b7823903cd053e01b804b08a6001c79c821f0cb621bc79e8543027a3cd208bc01900a203fc0a78117128e014400c80ff029e045c00a8007015e055c0b38f65266620ec7ec934721e238f20abc157002a001c608415788a6005401b8e2b10de196c3de853b0a863f64568823d0392059c1588f68822f00540038f5f043e005422980071ebe00dc715886f0cb61ef42a18f631fb2045c7ad414f815e042c0a7807702ce001c8788eb123ae) (q (ReplayFast.packedGroup 6 0x16c32d8e16810302d401e8175013203cc87a402f800201f401e80b503aa187c01780d480e3118402c814b016a00f412e868f0121003603e800d00e2000405a803d04ba1a3c033916d012e475432280811e25026601e916d20d9025e000845303de019c32d8681000202d4033810702a2280c0d78555019a283c71c4071800201f405a803d001a187c017806700e1003603e802f000200f48b680970a4a019c32b84530c8a196c7a38f4910fa003204bc067050d02460838151259e13c203ec07d00ff0054000835125c2362a03ec07d000202e403388bb0b062b8c203805908c2052c042800100ce02e403e88bb0b0600bc090835100fe1ce461a8af880fb00bc03e806700022fa4042c25d0d1e00fc03b407d80ce36fc6d786451b8e019c22980cd0cb635d443e8dc8805f021401780150cae197c000807d1cb100be00095190002021401792e101d90216042818e810f05342824085800254641a8408380020094041805908c2052c13d408380020094863801517d609ea040c1ef21aa0ee4a4c855519b600cc12686d32971019e0008067004901de05c83af1726054c083817900ee4b3a03fc23900dd019e00091a7002a019c03f80071d2501e61d78aa5006601e4391858880ff019c32b800104a2004a03ed2e1002501e603783af154a155434640778042039a037c3b90ea215541e3406780ce01bc03b806780ce005474a40778c8a019c1a0406f800247f40b54067800201462008059004a02e47ca402980b210047e9400180ce000200cc6b3163500360668e34800300041a080150002001c0288e94800300a400680511ad2000469e806f00320a84053835880df00a4006800100322f4469e82a104ba199c6b580511ad20d64024c59706f205bc03f4029801a001c024800d1b7600a2024c0010032194c3328d668053001c00080190ca634fa006c049001a01bc014800100320a84053835480df00a4000801904ba02ec0068187046a00741ff8ac0805300340148ebb009300040c080188053000400c825d0176001c0068dbb236607dc12e8255037636dc014401d84ba061c11a91b3063500360008e850002006400383228003019c0068001003a01241ac40678cbe0002006c0010cbe0004024800d00de007400a80491a8a01446b4806700f201dc6b54079a2f613a203bc667000101be0248001001a012400e800100a235a45e7825d00ce008c67a80bb042e243c333847900fa35aa033c0010cbe012400e8d5705b6000202fc0210f9e43f410c8410801b0974333800c8093001c024801d1a410126329805f041a012202fc01d000e014467b805f00de1cc497b8d61089e019c2a1821315f64bca037c05f000e00740288cf7000234e4110845300cf007400381f5061a228202fc00700a200746ac8cf70076017c9c48d6080bf014400e80071ab233dc5078d0b026a01da028c65300010076132801c809f08ac07a872700de4fca000c04900a2031c0248051003a0064000804f000e20e2027c04f0456019c39883c325ee017c22985a9010220f47ee800e80cf019c6778cf7141e0322033c143141e08ac1d780f508a602942d4806b010220f43a484192219000600c801d00a2012403c8001000e047c672845300ce021c25f854301ad019e00c801d00a2012403c8001000e047c03380af00320074028804900f200042a98007010633d2000c04f02b61cc497b822b082e114c04c805f010220f441d87491fba3f643d5800119e1020632584691ac2151c6b6407980a2007400c8079000e032c003811f19ca12f4229854901ad01e6028801d003202140408079036902162d480a519cd019e08f80670101013e08f94c719ed0126028801d0032013c024807b010a047c67a836f028a0ee42ab84c7245645aca66408799e2022c6af4085898e05143a1805f000e10c202fc3cb014a02aa024c04f00a22cfc0244009860a0022024c05f00a2007400c808519fe39c4069844f097e001c69c85e900921b3a042c05f00a2007400c808519ca33c4182844f097e05b40048cf7000e33d410e85e30d9e1f743f9937d0245002625f844f0bd2092436787d10fba0022042c11f000e01e603c8d2080bf017c0278051003a02bc0429115037e008c971408580a2007400c80d319d6001c03c8d3880bf013c00e80af00be17d4042802329b9021600c805100be013c00e80af011602442a9864519ee020e1b9836e80bf013c0288b3f00a2007400c805f023e33d202fc00719ce5444690404f803a3444051808500a2007400c804f0106346468f870702820f2c94a80c1083e108c212920f03da45ac9c29037061e1a14941864500860f2c690805f06d610445d1405f83a218d40dc805e8107346467d8083042604dc229815f010d013e507801d010a02bc00c8051014634640718645016e020c94a81511a42114c212841f0cb6195c0c98ba7018a013c04b80e10b320cc487f83b90aaa06ba071c12f1a11028e0428051003a006406580d30146283c08f8cf108a614fc25d80d681bf12ec29f8707077a11fc0508d730bee212a06bccf5077a436a069c28919d5028e00c801d00a2021405180cb99de022c6ab40a3823e33d4672845300b502160288bbb003200740288085000e283c0518cef19ee03260d08cf08157082c67c40a3800e0294051864b1ab204e469c40a3a5ce) (ReplayFast.packedGroup 6 0x24e5dd8096811b056c0008089004e023422f83bd0bbe01c4898881b0f5212f4507810480e301c4041408d8342023404b80c700010236000808d029a054499e408d830e0004044802708be10740918a0f019a0432040c41d000101c60408001079600f486380b30c3a00948b6861b00e2041c0a8801b0732101a040c0010112009c01e80b308be00948b6861b030e023409185df0126187c0408121021a014c09b816281270004012861b02461904089408da0e60002045c3bf038501de003809280d70724590404f887a0342015c455005500fe1de8832802b03340c3401185be03c40d240018002003c0088109012d004603e861d0022020c01b8015030e0ebc0a9803f02b608ac2f490f90f9642c43a48bc12262041404f8a0f008e026407a928501be54d4009806b0c92024201fc0371499005601b8139236a0232008c07d00ce015422f861d007e041c05c8011075e054c03b94f11726026429d855902ca12ec027815b0bbe022c04f917701be0efc8ed92728023041c01f807d08be18740c38139049217a40088105027e4f64507848d08f202640d69165097624cc91e40098e0e13cc03240018012000426a8015014a02f401b85a9012e05ec0be811515ca09b471540bd804a030a052c0090002135405280148013000426a80150012004c544809e80130024006c025010500260aa861d0026020c05c8055007e041c004827b14062f4c7f48099034a024459783890d9a1d045788a8b15fa12a436a8aea8003069c006843d0916135400a845f0362018401b819f017a324c9e590f1000204420d8c00d004a02ac32680ec801b00340d3d107087a122c9e58159a1e2026408281a301bd003626a8015001a00dc878848b087a4f2c0aa8047013204140b6824701fa036c06e87cf279e13e429d855704f20242006c25d015e004c0418055246a0034320815a8187049494580aa814b16a4052809e817b46cc572407b817a347a013c07d002b0054013807b001d021e1a5808680f705642229295018608340c3807b0492069c056c45f009602b43e587ed012e273c08241a78322064c0558bf70ca202d2061c0c30343191c0ad40c3888a4a5404b40018002030a0cfc00108f5066e0008e408333000484e4197800252a20cac0011785064e0008bc4832300045e4418f800230020c4c0011971061e0008e6c830b00045f64183800232fa0c0c001197505fe0008cc882fb0004611417b8002309a0bac00119d905c60008d7882d700046f141698002332a0afc0011a9d056e0008e9e82af00047be414f80023e2a0a6c0011d9905260008ee6828b000462d41438002316209ec00118b904ce0008dd8826300047b9412f80023de2095c0011bb504a60008f80824f00046a54125800234ea091c0011e5d04860008f1a82370004794411980023caa08bc0011e65044e0008f2c82230004774410f8002390a086c0011c6504160008e0a8203000472440ff8002340207bc0011c7503ce0008e1e81df000477540ed80023532073c0011ef503960008cc081c700047a840e18002350206fc0011d15035e0008f5281ab00046e540d380023d3a065c0011db503260008cb0818b00047ac40bf8002352205ac0011aa502ae0008d28814700045e3409f800239f204cc0011d35025e0008e5a8123000475140838002345a03ec0011d3101ce0008ea080cf00046124055800230a2026c0011b4100d60008ddc805f00045f74027804a07bc0138001004a02e40f790c717da2fbc6e58155020e09ec02a8a03034a376c6f181650a3d00560008e99001e004c0008445252a193472d400f80023632004c1550011003604f89468013280c86f40018012000401280150b52029400480670002009400a800f00190056229802f002a00ec00680070026192c4588eaa805f114c00a800d000e07d40924015801a001c033816b1d0d003e86480b9002a114c0038e871cf6187c01a80e48013000400680250c36001c0268009001e365c000802503de003430d84531b1e364407b80271b15003e000800d004a186c003810c8013019c006804d04160004012861b000e003c8648073005e3804033800d04160004012800d2192186c2fa82a117c200246cc814517ed01ce033800d04160004012861b000e37046e48daf0a8601ca007c00d009a0004012861b0172001c66c800e809b000400680250c36001c6cb804d0106192c000800d004a186c6c780132192361c0978342809b019c000800d004a186c6c440099b22361c0048d6e805f00048708024801b0134017811f005e0004006805b00f90036017800d1cea01f404892950846025c026800d025e384a04bc1510002431c03382d527b102460068001218e3aa203ec00d1b29016e01e916c809b00340338e84801b0034169804d000201f432b805b002501f6006811f00f901fe3a98f6680fb075400a86450121013600a8e59001a047c00a807e801b003403e804c810f1114043409180ce000473d92e11d0d021e263808680fb01f40ea800d08a6024404b8001016a00f430f90c722da005474680df0a49025e00080b5007a187c05f4091802a000405a803d0c3e01fe0338e7a80fb01fc0ea405ba5c20402006c00d005f0094000400d80fa0754006802f04ba000401e916d069e02d430f808103de041c0a890ad004247ac97f855508a6))) (q (ReplayFast.packedGroup 6 0x1ee43de8825006e012c01680f7026a00240c383b302a65304556402d8aaa4b6a013c465015e04f407980cb17821ef40468026805702b40a44017803a002c0028011001e059c0148037009611941ff885d0b2e01745f28a0f005600bc01691010f821f0c3dc8ffd01ea4cfc004817f030e0de482b8016805b03cc0168e66805f03440a4402b8ea2044c8a34029804a00ec01581930322165c1bc816f02ad00760078025000a002c0ba804d0096059c099801d01aa116450782e702e1007600580050022003c0268185005e0de42cb816f0cba05aa00bc0170042047490c400f802200140058029001e283c01880410f7a00c4025825d00e202bc2328035011a007401384bd031d010601b8bc1020900d601b80f717821f043e187b91ffa019499f84f305220312018c167006e097403880af08ca0624069808d25da009e0238081278e15ec049401d88b20efc1ad87a8802300140088061004e02ec018801d006a0104a4180ee808304e432a8e66806b00dc025855510fa00d40778131021e440409a87bd0f821f0c7ec87b91ffa00240c383b302a606bc0d58a9501fa05940314035806e012c09c814901e62f043e087c30f723ff4032800901fa4e3c0c34031806a1964026402d826a1bfc2a5900c804f004400e800f005a009c01b810500fa2f043e18ffd267e0242013c011000a21f400e8aa50df6041403e821f199e23643e18ffd09e500460088027004a00ec0ba802ba5ae0382013c011000a0074015802701c202fc1df8459141e03fc25e8031016a0d3499f403188b20efc2aa950325b5009e0028027005a00c40c3804101ae04c404d810e80830014013802d0062061c0208655018a026c08040418caa04ba018c03101ca0212018c031010a054c33a867f0d86063c0b48733026a1bfc3668b4480630624042402d941e0012015c01d002200140ba80d5026611645078171005e03340428186804f02e4037807904710076002816700150046002800b00220074012803b017608940b380bf141e53d40fb819f155e2b3c546401d8016469c041401180a205d2002c15b0022007401680050062038c0888459044a44043f087c10f72099c8604005805600b400e801108ba010400285a908ba032c0a18145004d010622e801d0022001401dc025015500c60128126805b0074008800b08c600ac1ff8e3117ca236c01681110cba0124094402d9c62236c012845d012e089404187e1047a01aa015c011016200c4008801f8cba02c200ec011025601340128175009600747628132803b0614095800b003a007c06a81a3007500760088025017605d400e804c8023003c12e80af001600442d4810b04a200ac0c18181043e038c9a1812680570974057810b005600a61288082802302640078029002200ae66787bd104a273406f40118022003c014804b006e033c0828463002214f425d800f005203e40c3845d04ba02bc005804701820c2c95a821f199e1f843de823d1fb207244798165227610d4267863900d216740154029802214f425d845d001e13540058029008202e40168559020e53c40c387390e0e0574530834c80830454070402d805a178c020816d024603da020c53d0976413c06f402d8016010429e84bb020e04fc8a08165005a413c064402d820e04fc8a083b902e6030408380b904ba02bc877814e8053020c05c802880574a4487f9092802301f4007825d015e002c008801f02b1009e4e68827105a42c43dd87d10a110046008802721e2002a013c105013200ac9a340118016013c008802701d9004605c802921e202e402090c5091603ac0aa81070c5e01d406d80dd075e2a0403682cf005a004203ac0b904ba02bc887848b01d60554083862f2846280c0818f6701d253540d283910c6d013e005843d0aae4384093804f221e122c0238155202a01d407f80a50d5e16042ae855f00f6137c0f0816d030e530c078823903322d3201dd0f102e100ae21d87ca80271bfc83d400388fe12ec152820720d600ac56e910b092a000c38387050dfa04ec2f0882707821f7c339400b813e002c007811f02b6018405d8097046a087c4748005121e4e6c22e84b300fa02642a98ac48017003c08f80250026057c0558225112203b401d93730f7a3f643e287af044a471c11f800524b2038422e800b0b2e049c0548165228e055e32e80b4823f003c08f809e829f454414981cd047104e601b910103b625ba040c825278e4d3c21a80808247014c015411580a6178c015402988c60164200917707ee00a417f8fba822741a431b410988ba12fc1f8927881eb197408040d18cba04ba061c659021d02f60a780c525ae05aa056d2d701a502960b083b10e52516c28287a1279e13143a98b42807f159c2f1803e812710942f985f125220f82046c5f304e902062f8907f0926115a038c9c10215009e32a80b4802700940924001811a009c0408001002639840494013810201c404991490c9a1f344148099139a004c04f8ebb01bd0236006808117760002013c02701120002040c08d000202240138081077a01c4052815727d6057a052c089004e0ef403885df0132201c40d913101050236012800100b6061c0448027010201c40ad847f077a177c38380990a7a2d1a040c1a1012e020404f4071811a000410680a5048609740c38071141e02b2052c08d0002) (q (ReplayFast.packedGroup 5 0x242d4807d0106041404d81968013061c03e8707013e04141b5847f097a04dc14b40038006007c04b4003800a1074001804b000a0024008800f003a000c0028009002201dc00c800f813e001400a80090006004403b83bd191e084c00781110cba04a2007c04b002e003c07a401781f603ca00ac009000a000c0088077002e061c00d855912ba1ce40108015029a045c111839715ea2dcc5c780950316067480e40158006005c00d8015030d00863808707025d006e04e8004802f001400180090022012c00b801b003b007408c401b800a000c0048011002e01dc00cc0990072012c00c8ec500f900660a48e6708fe1bfc2a04017800a402464793492456063404340118022031c0c38b3f002a006c08d401180c2050459f8011030e005408c811b0976178c045812108c6017c2cb92950846109406c812c802b01f423f913110423ff405080988023050412e80af016e08a41d781d905264b1c20f8423084a4e145d38fb88013000c00480150022117402585e3002e12fc93c9105077a053200bc0c301e500560048015000a031c00b4009802a000c03080050012006200ec14d1d8a046a00cc061001710440054009828210442c180c7030e01f4004870716762e8c39c83b917160c741978b8300322df200ac00300c210440028b3f0015004608c80e715e60442005c58303ee067c5ae800986d6027a001c0050006002400581270326029c0708011017e117400a82eb007500560e2801501fd004600581270326029c070901304fe00ea005c2510049002600180050016049c076845d002202fc00e80ff00120056022916d0029007607681c50011004607690130011002e83980048007001400580030022020c2d4802500b6061c03e801b01321c1c10381968023000c0058011004a001402d8017830e01f40cd801b0e0e005c09b810480370464086845d0199005e1b581468007002c0028089002e0074211801b0042049409380a3032a02fc0708053000500860a08025016607bc02d803d0d02061c010855912ba1ce4a82807c804307bc86a938527620ee4a4c824d29aa51b43698021025a483c533401b800a002c00b84070022009402d801a803b05049018082802f0014005808308c6050401285fd0166547401e8059084610940a589d1270a535400b855927ae0b5c2cf833d00d218fc3ff822c802f44ac03f863a8023049409380bf01da117423f84bb007d002e0058004801f178c11f81088017431c59f803b00ee055a004c659007500160ad8005001600440078025017600740b38029006e005c507802b004e44043e18ffd001203d499f80bc801344043e18ffd0f82) (ReplayFast.packedGroup 3 0x8073000e056c0018005001611040a892952679000e0028003001600240b3800d141e01f402b8105097a012c882806708b2029c06f400d83a6025a005c00b030e00140018009001e283c03e809f0e0e0034082400b813e002403080050006003c03e8151008630fc5078465007211fc898800b00aa041440d8821104612f47fe87bb0026445c04880fd0aaa1d441d99123006606a44cf87230da605dc0bc80df011e0a3a007c06703f9002e063800a801b12f409b948e8013002412e800c8013001401d80b722de001401d80af0006031c0118187141e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37018 : (runProg 6 (evenMask 217) (s37018,get4 s37018 0) p37018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s37018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1046 21),Z4506,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1848,(R Z6264 u104 104),Z1848,Z1848⟩,⟨(R u56 Z2764 56),Z7036,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z192,Z3840,Z192,Z192⟩,⟨Z1238,Z4726,Z1238,Z1238⟩,⟨(R u44 Z2131 44),Z6491,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2936 121),(R (R Z7526 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R Z4043 u8 8),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u91 Z1430 91),Z4906,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R Z6771 u104 104),Z2377,Z2377⟩,⟨Z3173,Z7680,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z806 80),Z4268,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1584 91),Z5656,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2589 u82 82),Z6930,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u56 Z3281 56),(R Z7811 u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1109,(R Z4566 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1890 101),(R (R Z6368 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2808 56),Z7337,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4765 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z6554,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4104,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1505,Z5072,Z1505,Z1505⟩,⟨Z2414,(R (R Z6804 u18 18) u82 82),Z2414,Z2414⟩,⟨Z3196,Z7737,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z822 80),Z4316,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1632 u16 16),(R Z5776 u36 36),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2641,(R Z6974 u104 104),Z2641,Z2641⟩,⟨(R Z3314 u120 120),Z7842,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1152 21),Z4616,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1938 101),(R (R Z6391 u18 18) u82 82),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2860 56),(R Z7372 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3984 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1381 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R Z6616 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7566 u18 18) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4152 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1527,Z5176,Z1527,Z1527⟩,⟨Z2438,(R Z6848 u104 104),Z2438,Z2438⟩,⟨Z3219,Z7761,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z954 27),Z4362,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5986,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2676,Z6996,Z2676,Z2676⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z1203,Z4667,Z1203,Z1203⟩,⟨(R u101 Z1995 101),Z6470,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2876 56),(R (R Z7508 u18 18) u82 82),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4011 u8 8) u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1398 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6695,Z2345,Z2345⟩,⟨(R u57 Z3106 57),Z7656,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4214 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1546,(R Z5380 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6876,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7785,Z3262,Z3262⟩⟩,⟨⟨Z1014,Z4452,Z1014,Z1014⟩,⟨Z1763,(R (R Z6048 u18 18) u82 82),Z1763,Z1763⟩,⟨(R u37 Z2706 37),(R Z7014 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4520,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6355 u18 18) u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2784,(R (R Z7311 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1248,(R Z4748 u8 8),Z1248,Z1248⟩,⟨Z2160,Z6509,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R (R Z7530 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4050,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1476,(R Z5014 u36 36),Z1476,Z1476⟩,⟨Z2381,Z6776,Z2381,Z2381⟩,⟨Z3179,Z7684,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z810 80),Z4280,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1591 91),Z5691,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u82 82),(R (R Z6949 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3293,(R Z7815 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R Z4580 u36 36),Z1135,Z1135⟩,⟨(R u101 Z1894 101),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2815 56),Z7341,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3886,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R Z1330 u10 10),(R Z4777 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2227 44),Z6562,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R (R Z7554 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4122,Z666,Z666⟩,⟨Z1509,(R Z5078 u36 36),Z1509,Z1509⟩,⟨Z2420,(R Z6821 u104 104),Z2420,Z2420⟩,⟨Z3200,(R Z7742 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z826 80),Z4326,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1642 80),Z5799,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2647,Z6979,Z2647,Z2647⟩,⟨Z3319,Z7846,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4628,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R Z1957 u104 104),(R (R Z6395 u18 18) u82 82),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2864 56),(R Z7376 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3991 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z4815 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6626 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7642,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4163,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1533,Z5196,Z1533,Z1533⟩,⟨(R u44 Z2446 44),(R Z6857 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3236,Z7765,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z971 91),Z4380,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6000 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,Z7000,Z2683,Z2683⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨(R u56 Z1210 56),Z4674,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6476,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2881 56),(R (R Z7512 u18 18) u82 82),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4018 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R Z4874 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),Z6719,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7662 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z737,Z4224,Z737,Z737⟩,⟨Z1550,Z5431,Z1550,Z1550⟩,⟨Z2562,Z6881,Z2562,Z2562⟩,⟨(R u56 Z3266 56),Z7790,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z1025,Z4470,Z1025,Z1025⟩,⟨(R Z1788 u36 36),Z6064,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7024,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4532,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6359 u18 18) u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2800 u120 120),(R (R Z7316 u18 18) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3866,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u120 120),(R Z4754 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2164 u108 108),Z6520,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7535 u18 18) u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,Z4064,Z619,Z619⟩,⟨Z1496,Z5026,Z1496,Z1496⟩,⟨Z2389,(R (R Z6795 u18 18) u82 82),Z2389,Z2389⟩,⟨Z3184,Z7693,Z3184,Z3184⟩⟩,⟨⟨(R u80 Z814 80),Z4290,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u91 Z1598 91),Z5737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2619,(R (R Z6954 u18 18) u82 82),Z2619,Z2619⟩,⟨Z3300,Z7834,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4594,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z6380 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2849,Z7347,Z2849,Z2849⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3927,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1363 27),(R Z4785 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2235 44),(R Z6572 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),(R (R Z7558 u18 18) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,⟨Z1513,(R Z5092 u36 36),Z1513,Z1513⟩,⟨Z2430,Z6826,Z2430,Z2430⟩,⟨Z3204,(R Z7746 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z830,Z4336,Z830,Z830⟩,⟨Z1647,Z5852,Z1647,Z1647⟩,⟨(R u56 Z2652 56),Z6983,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3339,Z7851,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4644,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1961 37),Z6456,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2868 56),Z7392,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z499 74),(R Z3999 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1390 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6661,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,Z7647,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4182,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1538,Z5315,Z1538,Z1538⟩,⟨Z2464,(R Z6861 u104 104),Z2464,Z2464⟩,⟨Z3245,(R Z7771 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z980 91),Z4416,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6020,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2693,Z7005,Z2693,Z2693⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u56 Z1219 56),Z4686,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2096 121),Z6480,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2923 57),(R (R Z7517 u18 18) u82 82),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4024 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R Z4882 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,Z6726,Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R Z7666 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4242,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1558 27),Z5491,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,Z6920,Z2568,Z2568⟩,⟨Z3270,(R Z7803 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z1035,Z4480,Z1035,Z1035⟩,⟨Z1801,Z6077,Z1801,Z1801⟩,⟨(R u101 Z2738 101),Z7028,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1099 21),Z4552,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1883 37),(R (R Z6363 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2804,Z7332,Z2804,Z2804⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4759 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z6535,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z634,Z4092,Z634,Z634⟩,⟨Z1501,Z5064,Z1501,Z1501⟩,⟨Z2403,(R (R Z6800 u18 18) u82 82),Z2403,Z2403⟩,⟨Z3192,Z7728,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z818 80),Z4304,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1628,(R Z5761 u36 36),Z1628,Z1628⟩,⟨Z2627,(R (R Z6958 u18 18) u82 82),Z2627,Z2627⟩,⟨Z3309,Z7838,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4604,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6387 u18 18) u82 82),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),Z7361,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),(R Z3978 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u27 Z1377 27),(R Z4794 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R Z6608 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2982 121),(R (R Z7562 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,⟨Z1518,Z5141,Z1518,Z1518⟩,⟨Z2434,Z6837,Z2434,Z2434⟩,⟨Z3208,Z7756,Z3208,Z3208⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4348,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u80 Z1652 80),Z5966,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u56 Z2660 56),Z6989,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u71 71),Z4656,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z6461 u104 104),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2872 56),(R (R Z7503 u18 18) u82 82),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4006 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1394,(R Z4842 u8 8),Z1394,Z1394⟩,⟨Z2333,Z6673,Z2333,Z2333⟩,⟨(R Z3101 u108 108),Z7651,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z712 80),Z4196,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1542,(R Z5363 u36 36),Z1542,Z1542⟩,⟨(R (R Z2482 u104 104) u108 108),Z6872,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3257,(R Z7775 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z995,Z4428,Z995,Z995⟩,⟨Z1759,Z6040,Z1759,Z1759⟩,⟨(R Z2698 u120 120),(R Z7010 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3446⟩⟩,⟨⟨⟨Z188,Z3830,Z188,Z188⟩,⟨Z1230,Z4700,Z1230,Z1230⟩,⟨Z2117,Z6486,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R (R Z7521 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4032 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),(R Z4892 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,Z6730,Z2369,Z2369⟩,⟨Z3155,Z7676,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z760 80),Z4256,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2579,(R Z6924 u104 104),Z2579,Z2579⟩,⟨Z3276,(R Z7807 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z1039 u82 82),Z4490,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1814,Z6092,Z1814,Z1814⟩,⟨(R u56 Z2755 56),Z7032,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1049 21),Z4508,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1854,Z6280,Z1854,Z1854⟩,⟨(R u56 Z2766 56),(R (R Z7308 u18 18) u82 82),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z193,Z3854,Z193,Z193⟩,⟨Z1239,Z4728,Z1239,Z1239⟩,⟨Z2148,Z6492,Z2148,Z2148⟩,⟨(R u121 Z2937 121),(R (R Z7527 u18 18) u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4044 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,Z4918,Z1447,Z1447⟩,⟨Z2378,Z6773,Z2378,Z2378⟩,⟨Z3174,Z7681,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z807 80),Z4272,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1585 91),(R Z5666 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u82 82),Z6931,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R u56 Z3282 56),(R Z7812 u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,(R Z4568 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2810 56),Z7338,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4766 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z6556,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4112,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1506,Z5074,Z1506,Z1506⟩,⟨Z2415,(R (R Z6805 u18 18) u82 82),Z2415,Z2415⟩,⟨Z3197,Z7738,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z823 80),Z4320,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u80 Z1635 80),(R Z5777 u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2642,Z6976,Z2642,Z2642⟩,⟨(R Z3315 u120 120),Z7843,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3696,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1158 7),Z4620,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1939 101),(R (R Z6392 u18 18) u82 82),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2861 56),(R Z7373 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3986 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1382 91),(R Z4804 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z6618 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7633,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4154,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1528,Z5177,Z1528,Z1528⟩,⟨(R u44 Z2440 44),Z6850,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3232,Z7762,Z3232,Z3232⟩⟩,⟨⟨(R u91 Z964 91),Z4364,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5997 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2677,Z6997,Z2677,Z2677⟩,Z3376⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3778,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1205 56),Z4668,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1996 101),Z6471,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2877 56),(R (R Z7509 u18 18) u82 82),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4012 u8 8) u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1399 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6696,Z2348,Z2348⟩,⟨(R u57 Z3112 57),Z7657,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,(R Z4216 u36 36),Z717,Z717⟩,⟨Z1547,Z5403,Z1547,Z1547⟩,⟨Z2537,Z6877,Z2537,Z2537⟩,⟨Z3263,Z7786,Z3263,Z3263⟩⟩,⟨⟨(R Z1015 u18 18),Z4460,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7015 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4524,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1867 u104 104),(R (R Z6356 u18 18) u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2788,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2788,Z2788⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3861,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1249 u120 120),(R Z4750 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u74 Z2161 74),Z6510,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2942 121),(R (R (R Z7531 u18 18) u82 82) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4054,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,(R Z5018 u36 36),Z1483,Z1483⟩,⟨Z2382,Z6777,Z2382,Z2382⟩,⟨Z3180,Z7685,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z811 80),Z4284,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u91 Z1592 91),(R Z5711 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R Z6950 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3294,(R Z7816 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1136,(R Z4584 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1895 101),(R (R Z6377 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,Z7342,Z2819,Z2819⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z3895 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4781 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2229 44),Z6563,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),(R (R Z7555 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z668,Z4128,Z668,Z668⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2427,Z6823,Z2427,Z2427⟩,⟨Z3201,(R Z7743 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z827 80),Z4328,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1643,Z5820,Z1643,Z1643⟩,⟨(R u56 Z2648 56),Z6980,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3321,Z7848,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3745,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1167 7),Z4632,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1958,(R (R Z6396 u18 18) u82 82),Z1958,Z1958⟩,⟨(R u56 Z2865 56),Z7383,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z488 74),(R Z3992 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1387 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z6628 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z7643,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z704 74),Z4164,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1535,Z5199,Z1535,Z1535⟩,⟨(R u44 Z2447 44),(R Z6858 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3239,Z7766,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z973 91),(R Z4384 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨Z2687,(R Z7001 u104 104),Z2687,Z2687⟩,Z3384⟩⟩,⟨⟨⟨Z176,Z3786,Z176,Z176⟩,⟨Z1212,Z4676,Z1212,Z1212⟩,⟨(R u57 Z2067 57),Z6477,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2884 56),(R (R Z7513 u18 18) u82 82),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4020 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R Z4875 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2354 u38 38),Z6720,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7663 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u7 Z738 7),Z4226,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1551,Z5432,Z1551,Z1551⟩,⟨(R Z2563 u18 18),Z6882,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3267,Z7792,Z3267,Z3267⟩⟩,⟨⟨Z1032,Z4472,Z1032,Z1032⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨(R u101 Z2729 101),Z7025,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R (R Z6360 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2801 u120 120),(R (R Z7317 u18 18) u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3868,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1253 u120 120),(R Z4756 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2170,Z6521,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R Z7536 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R Z1498 u85 85),Z5029,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2390,(R (R Z6796 u18 18) u82 82),Z2390,Z2390⟩,⟨Z3186,Z7695,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z815 80),Z4292,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1603,Z5750,Z1603,Z1603⟩,⟨Z2621,(R (R Z6955 u18 18) u82 82),Z2621,Z2621⟩,⟨Z3302,Z7835,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4596,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z6382 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R Z7354 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z390 80),Z3963,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1364 27),(R Z4787 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2236 44),Z6588,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),(R (R Z7559 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,Z4135,Z679,Z679⟩,⟨Z1514,Z5095,Z1514,Z1514⟩,⟨Z2431,Z6827,Z2431,Z2431⟩,⟨Z3205,(R Z7747 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4342,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u80 Z1648 80),Z5854,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u56 Z2654 56),Z6986,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3341,Z7852,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1196 u85 85),Z4648,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6457,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2869 56),Z7395,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4000 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1391 91),(R Z4838 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,Z6662,Z2325,Z2325⟩,⟨Z3096,Z7648,Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4184,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1539,Z5327,Z1539,Z1539⟩,⟨(R u80 Z2465 80),(R Z6862 u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3246,(R Z7772 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z982 91),Z4420,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z6022,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u120 120),Z7006,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3434⟩⟩,⟨⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R Z1222 u8 8),Z4688,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z6481,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R (R Z7518 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4026 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R Z4886 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2366,Z6727,Z2366,Z2366⟩,⟨(R u121 Z3144 121),Z7673,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4250,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1559 27),Z5492,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2570,Z6921,Z2570,Z2570⟩,⟨(R u56 Z3272 56),(R Z7804 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z1036 u82 82),Z4484,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1811,Z6079,Z1811,Z1811⟩,⟨(R u101 Z2740 101),Z7029,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),(R Z4556 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1885 37),(R (R Z6364 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2805 u120 120),Z7333,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4760 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),(R Z6538 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4096,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1502,Z5065,Z1502,Z1502⟩,⟨Z2404,(R (R Z6801 u18 18) u82 82),Z2404,Z2404⟩,⟨Z3193,(R Z7733 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z819 80),Z4308,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1629 u16 16),(R Z5765 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2630,Z6971,Z2630,Z2630⟩,⟨(R Z3311 u120 120),Z7839,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u82 82),Z4610,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1904 101),(R (R Z6388 u18 18) u82 82),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2856 u120 120),(R Z7362 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z3979 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1378 91),(R Z4796 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R Z6609 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7563 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4146,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1519,(R Z5151 u36 36),Z1519,Z1519⟩,⟨Z2435,(R Z6840 u104 104),Z2435,Z2435⟩,⟨Z3209,Z7757,Z3209,Z3209⟩⟩,⟨⟨Z936,Z4352,Z936,Z936⟩,⟨Z1654,(R (R Z5974 u18 18) u82 82),Z1654,Z1654⟩,⟨Z2662,Z6992,Z2662,Z2662⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4662,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),(R Z6463 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2873 56),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4007 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),(R Z4846 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2336,Z6675,Z2336,Z2336⟩,⟨(R Z3102 u108 108),(R Z7652 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z713 80),Z4200,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1543,(R Z5375 u36 36),Z1543,Z1543⟩,⟨(R u57 Z2490 57),Z6873,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,Z7782,Z3258,Z3258⟩⟩,⟨⟨Z1008,(R Z4432 u36 36),Z1008,Z1008⟩,⟨Z1760,(R (R Z6045 u18 18) u82 82),Z1760,Z1760⟩,⟨(R Z2699 u120 120),(R Z7011 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3447⟩⟩,⟨⟨⟨Z189,Z3835,Z189,Z189⟩,⟨Z1232,Z4704,Z1232,Z1232⟩,⟨(R u44 Z2119 44),Z6488,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2933 121),(R (R Z7522 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,(R Z4038 u8 8),Z560,Z560⟩,⟨(R u91 Z1427 91),(R Z4901 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R (R Z6765 u18 18) u82 82),Z2371,Z2371⟩,⟨Z3158,Z7677,Z3158,Z3158⟩⟩,⟨⟨(R Z776 u71 71),Z4258,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1571 27),Z5601,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2581,Z6927,Z2581,Z2581⟩,⟨Z3277,(R Z7808 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z1040,Z4492,Z1040,Z1040⟩,⟨Z1815,(R (R Z6237 u18 18) u82 82),Z1815,Z1815⟩,⟨(R u56 Z2757 56),Z7033,(R u56 Z2757 56),(R u56 Z2757 56)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1051 21),Z4512,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1860,(R (R Z6353 u18 18) u82 82),Z1860,Z1860⟩,⟨(R u56 Z2768 56),(R (R Z7309 u18 18) u82 82),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3858,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1241,Z4732,Z1241,Z1241⟩,⟨(R u74 Z2150 74),Z6494,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2939 121),(R (R Z7528 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4046 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u21 Z1455 21),(R Z4956 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2379,Z6774,Z2379,Z2379⟩,⟨Z3175,Z7682,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z808 80),(R Z4276 u36 36),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u91 Z1586 91),Z5675,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u82 82),(R (R Z6947 u18 18) u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R u56 Z3284 56),(R Z7813 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z4572 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1892 101),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2811 56),Z7339,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1307,(R Z4775 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2224 44),Z6558,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),(R (R Z7552 u18 18) u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,⟨Z1507,Z5076,Z1507,Z1507⟩,⟨Z2417,Z6819,Z2417,Z2417⟩,⟨Z3198,Z7739,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z824 80),Z4322,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u80 Z1640 80),Z5789,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2644,Z6977,Z2644,Z2644⟩,⟨(R Z3316 u120 120),Z7844,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4624,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1940 101),(R (R Z6393 u18 18) u82 82),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2862 56),(R Z7374 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z4806 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R Z6622 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7637,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4158,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨(R u44 Z2441 44),Z6853,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3233,Z7763,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z967 91),Z4368,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5998 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,Z6998,Z2681,Z2681⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3780,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,Z4670,Z1206,Z1206⟩,⟨(R u101 Z1998 101),Z6472,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2878 56),(R (R Z7510 u18 18) u82 82),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4014 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z6715,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z7658,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z4218,Z724,Z724⟩,⟨Z1548,Z5405,Z1548,Z1548⟩,⟨Z2541,Z6878,Z2541,Z2541⟩,⟨Z3264,Z7788,Z3264,Z3264⟩⟩,⟨⟨Z1021,Z4464,Z1021,Z1021⟩,⟨(R Z1786 u36 36),Z6060,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2712 37),Z7022,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4528,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1868 u108 108),(R (R Z6357 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2797,(R (R Z7314 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3862,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u120 120),(R Z4752 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2162 74),Z6512,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2943 121),(R (R Z7533 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4060,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1494 u85 85),Z5021,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2386,Z6778,Z2386,Z2386⟩,⟨Z3181,Z7686,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z812 80),Z4286,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u91 Z1596 91),Z5735,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2600,Z2600⟩,⟨Z3296,(R Z7817 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R Z4588 u36 36),Z1137,Z1137⟩,⟨(R u101 Z1896 101),(R (R Z6378 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,Z7343,Z2824,Z2824⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3903,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u74 Z1345 74),(R Z4783 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2230 44),Z6564,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R (R Z7556 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,Z4130,Z669,Z669⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨Z2428,Z6824,Z2428,Z2428⟩,⟨Z3202,(R Z7744 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z828 80),(R Z4330 u36 36),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1644 80),Z5845,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2649,Z6981,Z2649,Z2649⟩,⟨Z3322,Z7849,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z4638,Z1181,Z1181⟩,⟨(R u37 Z1959 37),(R (R Z6398 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2866 56),Z7384,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z489 74),(R Z3994 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1388 91),(R Z4821 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z6657,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3069 44),(R Z7644 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z706,Z4166,Z706,Z706⟩,⟨Z1536,Z5210,Z1536,Z1536⟩,⟨Z2449,(R Z6859 u104 104),Z2449,Z2449⟩,⟨Z3240,Z7768,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z977 91),Z4398,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6012,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,Z7003,Z2688,Z2688⟩,Z3385⟩⟩,⟨⟨⟨Z177,Z3787,Z177,Z177⟩,⟨(R u56 Z1214 56),Z4682,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2086,Z6478,Z2086,Z2086⟩,⟨(R u57 Z2915 57),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4022 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),(R Z4876 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2355 u38 38),(R Z6723 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),(R Z7664 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4228,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1552,Z5443,Z1552,Z1552⟩,⟨(R Z2564 u18 18),Z6883,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3268,Z7794,Z3268,Z3268⟩⟩,⟨⟨Z1033,(R Z4476 u36 36),Z1033,Z1033⟩,⟨Z1797,(R Z6070 u104 104),Z1797,Z1797⟩,⟨(R u101 Z2732 101),Z7026,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3617,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1097 21),Z4544,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1880 37),(R (R Z6361 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u120 120),(R (R Z7318 u18 18) u82 82),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4757 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2175 44),Z6529,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2948 57),(R (R Z7537 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z622,(R Z4084 u36 36),Z622,Z622⟩,⟨(R Z1499 u85 85),Z5033,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R (R Z6797 u18 18) u82 82),Z2392,Z2392⟩,⟨Z3187,Z7719,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z816 80),Z4296,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨Z2623,(R (R Z6956 u18 18) u82 82),Z2623,Z2623⟩,⟨Z3303,Z7836,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨(R (R Z1144 u82 82) u85 85),Z4598,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6385 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),Z7358,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z391,(R Z3974 u8 8),Z391,Z391⟩,⟨(R u27 Z1368 27),(R Z4788 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2239 44),Z6600,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),(R (R Z7560 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,⟨Z1515,Z5104,Z1515,Z1515⟩,⟨Z2432,Z6833,Z2432,Z2432⟩,⟨Z3206,Z7754,Z3206,Z3206⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4344,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u80 Z1649 80),Z5872,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2656,Z6987,Z2656,Z2656⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3753,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4650,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1969 37),Z6459,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2870 56),(R (R Z7501 u18 18) u82 82),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4002 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1392 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,Z6663,Z2329,Z2329⟩,⟨(R Z3099 u108 108),Z7649,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4186,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1540,Z5328,Z1540,Z1540⟩,⟨(R u80 Z2471 80),Z6870,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3247,(R Z7773 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z985,Z4422,Z985,Z985⟩,⟨Z1749,Z6024,Z1749,Z1749⟩,⟨(R Z2695 u120 120),Z7007,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3441⟩⟩,⟨⟨⟨Z186,Z3828,Z186,Z186⟩,⟨Z1228,Z4690,Z1228,Z1228⟩,⟨(R u121 Z2106 121),Z6483,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R (R Z7519 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4028 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R Z4887 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6728,Z2367,Z2367⟩,⟨(R u121 Z3149 121),Z7674,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4252,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1560 27),Z5493,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,Z6922,Z2573,Z2573⟩,⟨(R u56 Z3273 56),(R Z7805 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z1037 u82 82),Z4486,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1812,Z6080,Z1812,Z1812⟩,⟨Z2753,Z7030,Z2753,Z2753⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1104 21),(R Z4560 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6365 u18 18) u82 82),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z7334,Z2806,Z2806⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4761 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6540 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7542 u18 18) u82 82) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4098,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z5066,Z1503,Z1503⟩,⟨Z2406,(R (R Z6802 u18 18) u82 82),Z2406,Z2406⟩,⟨Z3194,Z7735,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z820 80),Z4312,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1630 u16 16),(R Z5771 u36 36),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2632,Z6972,Z2632,Z2632⟩,⟨(R Z3312 u120 120),Z7840,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u101 Z1936 101),(R (R Z6389 u18 18) u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2857 u120 120),Z7367,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z406,(R Z3980 u8 8),Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z4801 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R Z6610 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7564 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4148,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1520,Z5165,Z1520,Z1520⟩,⟨(R u44 Z2436 44),Z6845,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3210,Z7758,Z3210,Z3210⟩⟩,⟨⟨(R u27 Z941 27),Z4358,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5976 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2665 56),(R Z6993 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z4664,Z1201,Z1201⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z6464 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u56 Z2874 56),(R (R Z7506 u18 18) u82 82),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4008 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1396 27),(R Z4847 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z6677,Z2341,Z2341⟩,⟨(R Z3103 u108 108),Z7654,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z714 74),Z4206,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1544,(R Z5376 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z6874,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,Z7783,Z3259,Z3259⟩⟩,⟨⟨(R Z1011 u18 18),Z4446,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1761,(R (R Z6046 u18 18) u82 82),Z1761,Z1761⟩,⟨Z2700,(R Z7012 u104 104),Z2700,Z2700⟩,Z3449⟩⟩,⟨⟨⟨Z190,Z3837,Z190,Z190⟩,⟨Z1233,Z4708,Z1233,Z1233⟩,⟨Z2122,Z6489,Z2122,Z2122⟩,⟨(R u121 Z2934 121),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,(R Z4040 u8 8),Z565,Z565⟩,⟨(R u91 Z1428 91),(R Z4902 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6767,Z2374,Z2374⟩,⟨Z3166,Z7678,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z804 80),Z4260,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1572 27),(R Z5611 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,Z6928,Z2584,Z2584⟩,⟨(R u56 Z3278 56),(R Z7809 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R Z1041 u82 82),Z4496,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1817,(R (R Z6238 u18 18) u82 82),Z1817,Z1817⟩,⟨Z2758,Z7034,Z2758,Z2758⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1057 21),(R Z4516 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6354 u18 18) u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2778 u38 38),(R (R Z7310 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3859,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1244,(R Z4743 u8 8),Z1244,Z1244⟩,⟨(R u74 Z2152 74),Z6496,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2940 121),(R (R Z7529 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z4048 u8 8),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1470,(R Z5013 u36 36),Z1470,Z1470⟩,⟨Z2380,Z6775,Z2380,Z2380⟩,⟨Z3178,Z7683,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z809 80),Z4278,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1590 91),Z5677,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u82 82),(R (R Z6948 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3291,(R Z7814 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R Z4578 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1893 101),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2813 56),Z7340,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u7 Z320 7),Z3884,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4776 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 Z2226 44),Z6560,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),(R (R Z7553 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨Z2418,Z6820,Z2418,Z2418⟩,⟨Z3199,Z7740,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z825 80),Z4324,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1641,Z5793,Z1641,Z1641⟩,⟨Z2646,Z6978,Z2646,Z2646⟩,⟨Z3317,Z7845,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3742,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4626,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1941 101),(R (R Z6394 u18 18) u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2863 56),(R Z7375 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3990 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),(R Z4810 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),(R Z6624 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7638,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4162,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1531,Z5192,Z1531,Z1531⟩,⟨Z2443,Z6855,Z2443,Z2443⟩,⟨Z3234,Z7764,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z970 91),Z4376,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5999 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,Z6999,Z2682,Z2682⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3783,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1208 56),Z4672,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6474,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u56 Z2879 56),(R (R Z7511 u18 18) u82 82),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4016 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z4869 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R (R Z6717 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7661 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u7 Z735 7),Z4222,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1549,Z5409,Z1549,Z1549⟩,⟨Z2553,Z6879,Z2553,Z2553⟩,⟨Z3265,Z7789,Z3265,Z3265⟩⟩,⟨⟨Z1022,Z4468,Z1022,Z1022⟩,⟨(R Z1787 u36 36),Z6062,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2714 37),Z7023,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4530,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6358 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2799,(R (R Z7315 u18 18) u82 82),Z2799,Z2799⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3864,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1251 u120 120),(R Z4753 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u74 Z2163 74),Z6513,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2944 121),(R (R Z7534 u18 18) u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,⟨(R Z1495 u85 85),Z5022,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,(R (R Z6794 u18 18) u82 82),Z2388,Z2388⟩,⟨Z3182,Z7691,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z813 80),Z4288,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1597 91),Z5736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R (R Z6953 u18 18) u82 82),Z2616,Z2616⟩,⟨Z3297,Z7833,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z4592,Z1141,Z1141⟩,⟨(R u101 Z1897 101),(R (R Z6379 u18 18) u82 82),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2845,Z7344,Z2845,Z2845⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3907,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1355 u82 82),(R Z4784 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2233 44),(R Z6570 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),(R (R Z7557 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,Z4132,Z670,Z670⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨Z2429,Z6825,Z2429,Z2429⟩,⟨Z3203,(R Z7745 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z829 80),(R Z4332 u36 36),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u80 Z1646 80),Z5851,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2651,Z6982,Z2651,Z2651⟩,⟨Z3326,Z7850,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1183,Z4640,Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z6454,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2867 56),Z7385,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z497 74),(R Z3996 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1389 91),(R Z4826 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z6659,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z7646,Z3074,Z3074⟩⟩,⟨⟨Z707,Z4178,Z707,Z707⟩,⟨Z1537,Z5282,Z1537,Z1537⟩,⟨(R u44 Z2452 44),(R Z6860 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3241,(R Z7770 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u91 Z979 91),Z4412,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6018,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2689,Z7004,Z2689,Z2689⟩,Z3386⟩⟩,⟨⟨⟨Z183,Z3816,Z183,Z183⟩,⟨(R u56 Z1216 56),Z4684,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2093 121),Z6479,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),(R (R Z7516 u18 18) u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4023 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R Z4880 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,Z6725,Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R Z7665 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z740,Z4230,Z740,Z740⟩,⟨(R u27 Z1554 27),(R Z5466 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2567 u18 18),(R (R Z6918 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u56 Z3269 56),Z7795,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z1034,Z4478,Z1034,Z1034⟩,⟨Z1799,(R Z6072 u104 104),Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z7027,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1098 21),Z4548,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1882 37),(R (R Z6362 u18 18) u82 82),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2803 u120 120),(R (R Z7319 u18 18) u82 82),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4758 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,Z6533,Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R (R Z7538 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,⟨Z1500,Z5039,Z1500,Z1500⟩,⟨Z2401,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2401,Z2401⟩,⟨Z3188,Z7721,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z817 80),Z4302,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1621,Z5752,Z1621,Z1621⟩,⟨Z2626,(R (R Z6957 u18 18) u82 82),Z2626,Z2626⟩,⟨Z3306,Z7837,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),Z4600,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z6386 u18 18) u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2854 u120 120),Z7359,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R Z3976 u8 8),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u27 Z1371 27),(R Z4793 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2242 44),(R Z6605 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),(R (R Z7561 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,Z4142,Z681,Z681⟩,⟨Z1516,Z5131,Z1516,Z1516⟩,⟨Z2433,Z6835,Z2433,Z2433⟩,⟨Z3207,Z7755,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z872 65),Z4346,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u80 Z1651 80),Z5956,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2658 56),Z6988,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4652,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1970 37),Z6460,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2871 56),(R (R Z7502 u18 18) u82 82),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4004 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),(R Z4840 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2330,Z6664,Z2330,Z2330⟩,⟨Z3100,Z7650,Z3100,Z3100⟩⟩,⟨⟨(R u80 Z711 80),Z4192,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1541,Z5354,Z1541,Z1541⟩,⟨(R u80 Z2477 80),Z6871,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3251,(R Z7774 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z989,Z4424,Z989,Z989⟩,⟨Z1752,Z6038,Z1752,Z1752⟩,⟨(R Z2696 u120 120),Z7008,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3443⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,⟨Z1229,Z4692,Z1229,Z1229⟩,⟨Z2112,Z6484,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R (R Z7520 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4030 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R Z4888 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6729,Z2368,Z2368⟩,⟨(R u121 Z3150 121),Z7675,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4254,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1565 27),Z5507,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2578,Z6923,Z2578,Z2578⟩,⟨(R u56 Z3275 56),(R Z7806 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R Z1038 u82 82),Z4488,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1813,Z6088,Z1813,Z1813⟩,⟨(R u56 Z2754 56),Z7031,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1105 21),(R Z4564 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1889 101),(R (R Z6366 u18 18) u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2807 56),(R Z7335 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4762 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),Z6552,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4100,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,Z5070,Z1504,Z1504⟩,⟨Z2407,(R (R Z6803 u18 18) u82 82),Z2407,Z2407⟩,⟨Z3195,Z7736,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z821 80),Z4314,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1631 u16 16),(R Z5774 u36 36),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2639,Z6973,Z2639,Z2639⟩,⟨Z3313,Z7841,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3691,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4614,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1937 101),(R (R Z6390 u18 18) u82 82),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2858,(R Z7371 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3982 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1380 91),(R Z4802 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R Z6611 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7565 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z4150 u36 36),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1524,Z5171,Z1524,Z1524⟩,⟨Z2437,Z6846,Z2437,Z2437⟩,⟨Z3211,Z7760,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z945 27),Z4360,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5984,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,Z6995,Z2675,Z2675⟩,Z3373⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3775,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1202,Z4666,Z1202,Z1202⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6469,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u56 Z2875 56),(R (R Z7507 u18 18) u82 82),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4010 u8 8) u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1397 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6678,Z2342,Z2342⟩,⟨Z3105,Z7655,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),Z4210,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1545,(R Z5379 u36 36),Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z6875,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3260,Z7784,Z3260,Z3260⟩⟩,⟨⟨(R Z1012 u18 18),Z4448,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1762,(R (R Z6047 u18 18) u82 82),Z1762,Z1762⟩,⟨(R u37 Z2703 37),(R Z7013 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3456⟩⟩,⟨⟨⟨Z191,Z3839,Z191,Z191⟩,⟨Z1235,Z4724,Z1235,Z1235⟩,⟨(R u44 Z2128 44),Z6490,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2935 121),(R (R Z7525 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4042 u8 8),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1429 91),Z4904,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,Z6768,Z2376,Z2376⟩,⟨Z3172,Z7679,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z805 80),Z4264,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u91 Z1580 91),Z5636,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2588,Z6929,Z2588,Z2588⟩,⟨(R u56 Z3279 56),(R Z7810 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u21 Z1044 21),Z4504,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1847,(R Z6262 u104 104),Z1847,Z1847⟩,⟨Z2762,Z7035,Z2762,Z2762⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37018 ok37018)
