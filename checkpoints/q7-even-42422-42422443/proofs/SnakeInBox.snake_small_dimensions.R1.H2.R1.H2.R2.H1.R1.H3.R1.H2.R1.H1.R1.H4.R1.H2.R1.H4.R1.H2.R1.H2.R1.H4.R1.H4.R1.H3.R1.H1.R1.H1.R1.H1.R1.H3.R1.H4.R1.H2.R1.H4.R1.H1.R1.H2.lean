import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s32449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035951066443415619) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 1112473779482869768) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 9445624755439914237964) (lf 14698569875) (lf 14698569875)) (lf 2007157)) (node (node (lf 95668115996806) (lf 7822194189957278826520) (lf 95668115996806) (lf 95668115996806)) (node (lf 483379) (lf 1112492473865175088) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 8191147092427720228900) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527037)) (node (node (lf 87421711769747) (lf 954873082634993692) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 130849870561360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181712604) (lf 1062946276331290672) (lf 17181712604) (lf 17181712604)) (lf 3178761)) (node (node (lf 88255274414894044227608610) (lf 9371810775139363586092) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 891787498379329544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307900350637) (lf 140746079141968) (lf 130307900350637) (lf 130307900350637)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 963857191340261406) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1112518859460280328) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038389123694614) (lf 1062926485121990668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1040503)) (node (node (lf 14161207443) (lf 9298023787849274884120) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 1153019922709741616) (lf 12685058213) (lf 12685058213)) (node (lf 1826911) (lf 8781541981979301953572) (lf 1826911) (lf 1826911)) (lf 141304358985951)) (node (node (lf 4093878285) (lf 9150539910550412492830) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 135805658841192) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676963) (lf 1062952873400860732) (lf 15906676963) (lf 15906676963)) (lf 3293467)) (node (node (lf 1026919682631049378) (lf 7896071253637961613364) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15302557896) (lf 9445723832432693313544) (lf 15302557896) (lf 15302557896)) (node (lf 131407411994799) (lf 1153051255569743976) (lf 131407411994799) (lf 131407411994799)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 1008905282241953844) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719399) (lf 990890333708189708) (lf 3288719399) (lf 3288719399)) (node (lf 8120967253) (lf 792718203792261146) (lf 8120967253) (lf 8120967253)) (lf 8523849851)) (node (node (lf 116560313417880) (lf 9298275989428408090648) (lf 116560313417880) (lf 116560313417880)) (node (lf 1368215) (lf 1071960077420576828) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 1153011673151111204) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808577)) (node (node (lf 2080595991) (lf 9298023796645367906344) (lf 2080595991) (lf 2080595991)) (node (lf 139101174472861) (lf 693629114774667272) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720846502) (lf 9445795918614033694780) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195179)) (node (node (lf 26940786647049) (lf 8486457142587358347328) (lf 26940786647049) (lf 26940786647049)) (node (lf 647235) (lf 8781343810401557757964) (lf 647235) (lf 647235)) (lf 7449944113) (lf 3408231))) (node (node (node (lf 1155085) (lf 1035945571703898198) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1062947928685772826) (lf 4362477609) (lf 4362477609)) (node (lf 14832853203) (lf 84669375315994) (lf 14832853203) (lf 14832853203)) (lf 68727329366077)) (node (node (lf 1677910025) (lf 7084324429206577840156) (lf 1677910025) (lf 1677910025)) (node (lf 16711688377) (lf 120952453726259) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 9445624775231123537968) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751809)) (node (node (lf 10625756967207314882584) (lf 8486529186987256873000) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 96114251527134608856825886) (lf 7305703361494888349704) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 893035) (lf 1062958370959196230) (lf 893035) (lf 893035)) (lf 3522871)) (node (node (lf 792726454291169416) (lf 1117015866312949856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 8707655913298387664908) (lf 7449731143) (lf 7449731143)) (lf 111830139851395718072385586) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 864774701003046936) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 846775145363636232) (lf 7315234829) (lf 7315234829)) (node (lf 7852499029) (lf 1062926485121794060) (lf 7852499029) (lf 7852499029)) (lf 7852564565)) (node (node (lf 113261375897734) (lf 9297933715856727310360) (lf 113261375897734) (lf 113261375897734)) (node (lf 1532083) (lf 98418102501424) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 9445525689442251440164) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131196)) (node (node (lf 837756402579759250) (lf 8265105201110486532124) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026781) (lf 999920075568562268) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772459235) (lf 9445795912016963928112) (lf 15772459235) (lf 15772459235)) (lf 3293449)) (node (node (lf 88255274414894044227608580) (lf 9150539918246993887276) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695665) (lf 8707754990291166740488) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307833233580) (lf 999920070535397468) (lf 130307833233580) (lf 130307833233580)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 864783497096069160) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 806234502648332300) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 9445795892225754628108) (lf 122609976533143) (lf 122609976533143)) (lf 2089207)) (node (node (lf 14295441555) (lf 1117002668952191000) (lf 14295441555) (lf 14295441555)) (node (lf 93696104730989123072213014) (lf 103359462211635) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186910) (lf 1062939679261327396) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 140204578824415)) (node (node (lf 10537361549) (lf 7084324435803647606824) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 6493884492663606050824) (lf 68723570745373) (lf 68723570745373)) (node (lf 134706081079461) (lf 990895279094595644) (lf 134706081079461) (lf 134706081079461)) (lf 3178785)) (node (node (lf 11745435815) (lf 8486511179185817124916) (lf 11745435815) (lf 11745435815)) (node (lf 12027664488512300269574) (lf 1062924286098735112) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1144045712696983758) (lf 3277149))) (node (node (node (lf 1188972293469052934) (lf 109964048859200) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11142328850567662002214) (lf 135799082123276) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1549291054145634328) (lf 846761397710192666) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980599003)) (node (node (lf 10671562903) (lf 6862945485923151052828) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 108863664291910) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 8117414165925346115632) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 10671579287) (lf 1117002670025932840) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 8707556831907562078216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500755045) (lf 108858631127110) (lf 66527500755045) (lf 66527500755045)) (lf 3326251)) (node (node (lf 57727649128457) (lf 9298122889031309770816) (lf 57727649128457) (lf 57727649128457)) (node (lf 876611) (lf 8117306059743079727116) (lf 876611) (lf 876611)) (lf 8657936489) (lf 3342701))) (node (node (node (lf 1206988891270258692) (lf 1144037460319125600) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318524493969) (lf 806241101328810020) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846151899) (lf 990876587396923418) (lf 16846151899) (lf 16846151899)) (lf 141304224768221)) (node (node (lf 10268893321) (lf 9297933718055750565916) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 122057803939920) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 1062946276331094064) (lf 8657838173) (lf 8657838173)) (lf 1157564759124410560)) (node (node (lf 1335331) (lf 7084360466799689891884) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 792708308187611144) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 9445795924111591833670) (lf 16040960235) (lf 16040960235)) (lf 3326269)) (node (node (lf 7181131821) (lf 9150593983432754987092) (lf 7181131821) (lf 7181131821)) (node (lf 1695943) (lf 846753701128798220) (lf 1695943) (lf 1695943)) (lf 2007251) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 756690508969213980) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 74774777298952) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482325) (lf 990868890815528972) (lf 16443482325) (lf 16443482325)) (lf 16712114389)) (node (node (lf 97316510998665) (lf 8264952076524132401176) (lf 97316510998665) (lf 97316510998665)) (node (lf 11363464596172608782372) (lf 990888683031461936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709890928797) (lf 846766896878944292) (lf 123709890928797) (lf 123709890928797)) (lf 9445872510601273245884)) (node (node (lf 981886983952621714) (lf 9298167905236374257692) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1112519964609069148) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772442787) (lf 8191246184813662093372) (lf 15772442787) (lf 15772442787)) (lf 3244301)) (node (node (lf 125905692565667) (lf 9298167914032467279916) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231119024) (lf 74773770665992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 1062970465587101788) (lf 1957999) (lf 1957999)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 837764098355052588) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 846775145632071692) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 738675006653104154) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 113643749955258445950943288)) (node (node (lf 12147990681) (lf 9298113859841822457880) (lf 12147990681) (lf 12147990681)) (node (lf 1515671) (lf 990895284127760444) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 990882084955062308) (lf 123710025195679) (lf 123710025195679)) (lf 9445881521099733975230)) (node (node (lf 121506572230797) (lf 7084387486198430908456) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 8190984947447971807240) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892455) (lf 999902478349353020) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 11745419399) (lf 8265006138411358617658) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 9445795890026731372552) (lf 127008023044231) (lf 127008023044231)) (lf 1144045712428351662) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 1026926277821235264) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 1153019920293822476) (lf 16040468655) (lf 16040468655)) (node (lf 6376104027) (lf 9445579727140221845530) (lf 6376104027) (lf 6376104027)) (lf 17114816699)) (node (node (lf 14429642899) (lf 8264898035527627112476) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 1112510067527876678) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 8781496952580097933360) (lf 1843297) (lf 1843297)) (lf 8658034753)) (node (node (lf 14966579351) (lf 9298113868637915480104) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808193998979228) (lf 7305649318299359805448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121032805) (lf 8191345269503022563398) (lf 8121032805) (lf 8121032805)) (lf 3309873)) (node (node (lf 92919941079177) (lf 9150593972437638709312) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 8781388846397831544844) (lf 1925327) (lf 1925327)) (lf 8657936433) (lf 3359091))) (node (node (node (lf 11543904397) (lf 7084252369413516525592) (lf 11543904397) (lf 11543904397)) (node (lf 106114751766673) (lf 98417297195044) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675162) (lf 8707863086577828479002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 32437539397651) (lf 7084360458003596869660) (lf 32437539397651) (lf 32437539397651)) (node (lf 8254873627) (lf 7986806864) (lf 8254873627) (lf 8254873627)) (node (lf 8657838161) (lf 990888682024828976) (lf 8657838161) (lf 8657838161)) (lf 3162371)) (node (node (lf 11208532131) (lf 900822191598682156) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 7305757404690416893960) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 1071977664975962192) (lf 16846282987) (lf 16846282987)) (lf 3408193)) (node (node (lf 1342130966965354530) (lf 9298276029010826690656) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510223439) (lf 8707709956493916209164) (lf 6510223439) (lf 6510223439)) (lf 2023603) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 963856091828633628) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 999897532694511624) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 999876090070286348) (lf 1761367) (lf 1761367)) (lf 16443547861)) (node (node (lf 10109185075051814371347) (lf 8412553050711841521688) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12685090997) (lf 135801498042416) (lf 12685090997) (lf 12685090997)) (node (lf 1008927827197329564) (lf 8117459195324550135844) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 115457138711704186634747966)) (node (node (lf 6241361947) (lf 9372062967922403770396) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977629) (lf 135805524607080) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930430971941) (lf 9445624781828193304636) (lf 59930430971941) (lf 59930430971941)) (lf 3522835)) (node (node (lf 125906229502117) (lf 8412724199592309817390) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674953) (lf 8191345235418162102280) (lf 15369674953) (lf 15369674953)) (node (lf 8523735087) (lf 1062971565098729566) (lf 8523735087) (lf 8523735087)) (lf 3342673))) (node (node (node (lf 1630343) (lf 1008900884195442732) (lf 1630343) (lf 1630343)) (node (lf 1062952877965025420) (lf 76971183071244) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167513) (lf 6936768489915630878746) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284664)) (node (node (lf 98966516727954) (lf 8412724187497681911832) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466519) (lf 1062952873400696883) (lf 1466519) (lf 1466519)) (node (lf 123710025097375) (lf 999889284209819684) (lf 123710025097375) (lf 123710025097375)) (lf 70927023841401)) (node (node (lf 14832607389) (lf 7896071247040891846696) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021037) (lf 9445363544462503018504) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 1062952873401057340) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 1384489) (lf 9298167921729048674362) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 693631313797922828) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449976913) (lf 3342687))) (node (node (node (lf 756688309946753158) (lf 123158725263456) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1450033) (lf 98416626106394) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 8707755000186771390490) (lf 6376087579) (lf 6376087579)) (lf 70926889492573)) (node (node (lf 7895918115861830975622) (lf 9297915703657241051164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 135802974437446) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 8191246178216592326704) (lf 6510338141) (lf 6510338141)) (lf 141304359002305)) (node (node (lf 4362330137) (lf 8412724196293774934056) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 738665112659066888) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 9445723866517553774662) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 101716168319113) (lf 9372062987713613070400) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 792710505600253964) (lf 5436465223) (lf 5436465223)) (lf 7047094321) (lf 3252619))) (node (node (node (lf 11745353873) (lf 7822176175558769311768) (lf 11745353873) (lf 11745353873)) (node (lf 864788446912544912) (lf 98417297391652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 68725987057693) (lf 6936768495413189017636) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 10404224882845128286226) (lf 8264979100320919928860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855787295844221082) (lf 129750358917200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 999895881279586352) (lf 141302345490653) (lf 141302345490653)) (lf 3318163)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 846751503716155400) (lf 4362575921) (lf 4362575921)) (node (lf 8389501029) (lf 1071978764487606352) (lf 8389501029) (lf 8389501029)) (lf 3211591)) (node (node (lf 4094042157) (lf 9372081032898448162936) (lf 4094042157) (lf 4094042157)) (node (lf 14430150867) (lf 8191246158425383026700) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 13422952515))))) (node (node (node (node (node (lf 155653) (lf 1135030259721961539) (lf 155653) (lf 155653)) (node (lf 7315234853) (lf 806234502379896840) (lf 7315234853) (lf 7315234853)) (node (lf 981902380739747986) (lf 990868890010124300) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389599349)) (node (node (lf 113260302041222) (lf 7895981166252251250712) (lf 113260302041222) (lf 113260302041222)) (node (lf 417827) (lf 891811144321777712) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 792723701350400036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 963880281889751068) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 135805658841168) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 1071953475720249392) (lf 6913040483) (lf 6913040483)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 1008916279237279788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 8117459179931387346952) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127639725) (lf 1071986461069115472) (lf 139104127639725) (lf 139104127639725)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 774711504548495400) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1071955126732570632) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976631495) (lf 1071933684510949388) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 14161240211) (lf 963880281621315608) (lf 14161240211) (lf 14161240211)) (node (lf 16443220149) (lf 1153057306105086000) (lf 16443220149) (lf 16443220149)) (node (lf 69825364451415) (lf 990882084149657636) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985919)) (node (node (lf 6241361933) (lf 9150548917749667250206) (lf 6241361933) (lf 6241361933)) (node (lf 33538661785629) (lf 140749501890664) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497681061) (lf 1071960072789819452) (lf 130307497681061) (lf 130307497681061)) (lf 3326235)) (node (node (lf 1026919682631073957) (lf 8265006135112823734324) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1867988) (lf 999873891047030792) (lf 1867988) (lf 1867988)) (node (lf 140203773485231) (lf 1153052355081388136) (lf 140203773485231) (lf 140203773485231)) (lf 3178845))) (node (node (node (lf 1188963496369373188) (lf 864793392700719162) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228259887) (lf 999897532962947084) (lf 4228259887) (lf 4228259887)) (node (lf 6510256153) (lf 8707655920994969059354) (lf 6510256153) (lf 6510256153)) (lf 8389615675)) (node (node (lf 1237015) (lf 6346391615862070296604) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 1153024870713393212) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 8781713118765142343716) (lf 140202699579551) (lf 140202699579551)) (lf 8658083937)) (node (node (lf 6375596059) (lf 963880282695057448) (lf 6375596059) (lf 6375596059)) (node (lf 139100905971885) (lf 8117261021547782684680) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108012517094375590) (lf 9445804925813288452156) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244331)) (node (node (lf 57727649128485) (lf 8265105220901695832128) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 6493992581253686394892) (lf 745551) (lf 745551)) (lf 8657952849) (lf 3178861))) (node (node (node (lf 147336437276676) (lf 1035951069262037088) (lf 147336437276676) (lf 147336437276676)) (node (lf 11215908654132681343016) (lf 1112518860668239898) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846135515) (lf 1062934181703188506) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 3825410057) (lf 900814493943431196) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 120958292295760) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 990888681219424304) (lf 6510338129) (lf 6510338129)) (lf 141304224555201)) (node (node (lf 1297089473536049180) (lf 9150611973642008690728) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575611) (lf 792708306576998408) (lf 12953575611) (lf 12953575611)) (node (lf 909419) (lf 1071965570348154950) (lf 909419) (lf 909419)) (lf 3359035)) (node (node (lf 828755251310133384) (lf 1117018065336205412) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 8781442889593360089100) (lf 7449862223) (lf 7449862223)) (lf 2023669) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 109961364504600) (lf 286727) (lf 286727)) (node (lf 33538393350181) (lf 891811141637423112) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832804051) (lf 1071933684510752780) (lf 14832804051) (lf 14832804051)) (lf 7852564533)) (node (node (lf 9731940489) (lf 6862999526919656341528) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 96765009854512) (lf 1466531) (lf 1466531)) (node (lf 139103053766869) (lf 7305757420083579682852) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345000124)) (node (node (lf 981871590655615122) (lf 8412724189696705167388) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311931) (lf 120958292394076) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789603) (lf 9445804919216218685488) (lf 15369789603) (lf 15369789603)) (lf 3326217)) (node (node (lf 95119098552483) (lf 8265105209906579554348) (lf 95119098552483) (lf 95119098552483)) (node (lf 869299194305118384) (lf 8781541966586139164680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 138554371817644) (lf 8707863122861712195676) (lf 138554371817644) (lf 138554371817644)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 109962438246440) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 1112479277309526028) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 9445804899425009385484) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023655)) (node (node (lf 12147990675) (lf 7896161310237346398232) (lf 12147990675) (lf 12147990675)) (node (lf 1515699) (lf 103366106153020) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 1071946878650286116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943)) (node (node (lf 12684861595) (lf 8264916056523206393896) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 7305541231908302716936) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676901) (lf 8707854098070271393852) (lf 15906676901) (lf 15906676901)) (lf 3211553)) (node (node (lf 15503532199) (lf 9150593965840568942644) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 1071931485487693832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1144045712696983726) (lf 3293533))) (node (node (node (lf 1188972293469052932) (lf 954868683783176256) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879702695) (lf 1062947927746248716) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956272664) (lf 8117414153830718210074) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980598971)) (node (node (lf 10268893319) (lf 7084306414808068325404) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 108859637760070) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 8191201142220318539824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658067553)) (node (node (lf 12819095707) (lf 7896161319033439420456) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401697948) (lf 8781343808202534502408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121032807) (lf 1062958370958999622) (lf 8121032807) (lf 8121032807)) (lf 3359023)) (node (node (lf 57728185999369) (lf 9371909865326282195008) (lf 57728185999369) (lf 57728185999369)) (node (lf 876635) (lf 8191093036038052151308) (lf 876635) (lf 876635)) (lf 7315726417) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 1117019161089736806) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783057) (lf 1112485875990003748) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967070875) (lf 8707854079378573721626) (lf 14967070875) (lf 14967070875)) (lf 141304224768189)) (node (node (lf 12416393353) (lf 9371720694350722990108) (lf 12416393353) (lf 12416393353)) (node (lf 4228358203) (lf 135804584968272) (lf 4228358203) (lf 4228358203)) (node (lf 794717) (lf 1071953475720052784) (lf 794717) (lf 794717)) (lf 1157564759124213952)) (node (node (lf 303139) (lf 8264952087519248678956) (lf 303139) (lf 303139)) (node (lf 12819325103) (lf 8707655911099364409352) (lf 12819325103) (lf 12819325103)) (node (lf 15906726115) (lf 999920069864292432) (lf 15906726115) (lf 15906726115)) (lf 3277119)) (node (node (lf 1342104577880981538) (lf 8486511197877514797142) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040845519) (lf 8117414146134136815628) (lf 16040845519) (lf 16040845519)) (lf 2007219) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 774704907478728732) (lf 548899) (lf 548899)) (node (lf 59927477755949) (lf 135798813491208) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810645) (lf 8707854071681992327180) (lf 1810645) (lf 1810645)) (lf 16712114357)) (node (node (lf 96766755176584) (lf 9297969744653746339864) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363716799950966136882) (lf 1112510066051481648) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218653) (lf 8707709969688055742500) (lf 139103322218653) (lf 139103322218653)) (lf 2089087)) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 122057804021854) (lf 33539064438813) (lf 33539064438813)) (node (lf 1053968771944571042) (lf 891816087292264508) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3260685)) (node (node (lf 125906229436579) (lf 9371954890327439704108) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620096901296) (lf 1062924286098538504) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8523735147) (lf 1071977664976060508) (lf 8523735147) (lf 8523735147)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 864785696119324716) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580074636) (lf 1112492471449255948) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9076798001593970114710) (lf 738675008263716890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956283577)) (node (node (lf 14295474329) (lf 8265105198911463276568) (lf 14295474329) (lf 14295474329)) (node (lf 2023609) (lf 999902483382517820) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 8707854084876131860516) (lf 140202833862871) (lf 140202833862871)) (lf 9445881518900173848766)) (node (node (lf 121508719730843) (lf 900822191330246696) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665325) (lf 630578721601978376) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616135) (lf 8707863105269526151228) (lf 61029942616135) (lf 61029942616135)) (lf 3178789)) (node (node (lf 15503581351) (lf 9298023806540972556346) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865450695) (lf 6493947545257412608012) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9372022478413690945710) (lf 3244383))) (node (node (node (lf 110511187435657) (lf 1116998270368809024) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452263) (lf 806241100657721370) (lf 16040452263) (lf 16040452263)) (node (lf 6241869907) (lf 891797393983979546) (lf 6241869907) (lf 6241869907)) (lf 16846250171)) (node (node (lf 10671546503) (lf 8412471988117571960860) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 999907980940656710) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 9445579739234849751088) (lf 6510338141) (lf 6510338141)) (lf 8657838145)) (node (node (lf 14966841503) (lf 8265105207707556298792) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 738665111048454152) (lf 4362592315) (lf 4362592315)) (node (lf 7047258153) (lf 990900776652734534) (lf 7047258153) (lf 7047258153)) (lf 3375413)) (node (node (lf 97318121824393) (lf 9298167925027583557696) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 9445471633052583362572) (lf 1925339) (lf 1925339)) (lf 7315529777) (lf 3391859))) (node (node (node (lf 11544002701) (lf 8264843990133075312664) (lf 11544002701) (lf 11544002701)) (node (lf 106114751733905) (lf 90167940087844) (lf 106114751733905) (lf 106114751733905)) (node (lf 1810525) (lf 1062934181703385114) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 50031738724379) (lf 8264952078723155656732) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 16576741456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794705) (lf 8707854091473201627184) (lf 794705) (lf 794705)) (lf 3195139)) (node (node (lf 15235063971) (lf 8264979109117012951084) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 846751502105542664) (lf 17114325167) (lf 17114325167)) (node (lf 1126030764565946594) (lf 1153042459476590672) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440961)) (node (node (lf 1342130966965370914) (lf 9372063005305799114848) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 184724396580942) (lf 9445579719443640451084) (lf 184724396580942) (lf 184724396580942)) (lf 2056419) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 1008892088102420508) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 98415418343432) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 8707863078881247084556) (lf 5839151175) (lf 5839151175)) (lf 16443547829)) (node (node (lf 1237139) (lf 9297996766251510611992) (lf 1237139) (lf 1237139)) (node (lf 12416622757) (lf 1062947930162167856) (lf 12416622757) (lf 12416622757)) (node (lf 1135030266232520860) (lf 8191246171619522560036) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 115457138711704186634616894)) (node (node (lf 33537051025421) (lf 7084324430306089467934) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 130849266532403) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328477483045) (lf 990895278289190972) (lf 64328477483045) (lf 64328477483045)) (lf 3162395)) (node (node (lf 810742502202319010) (lf 7084387492795500675124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15302557896) (lf 990866691792273416) (lf 15302557896) (lf 15302557896)) (node (lf 69826438324327) (lf 1071978764487688286) (lf 69826438324327) (lf 69826438324327)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 1135001673762045996) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 98415686582284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967255) (lf 7305703371390492999706) (lf 8120967255) (lf 8120967255)) (lf 136905708437688)) (node (node (lf 116558702772370) (lf 9150593950447406153752) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564839) (lf 1062952878165819452) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8781650068370359042084) (lf 140202833862815) (lf 140202833862815)) (lf 8658083965)) (node (node (lf 121508719730829) (lf 8265006128515753967656) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 6493947543058389352456) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143526599) (lf 1071960072790016060) (lf 131407143526599) (lf 131407143526599)) (lf 3326245)) (node (node (lf 22542605918217) (lf 1008916280579457088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442438) (lf 8117261023746805940236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7449976881) (lf 3514795))) (node (node (node (lf 900803498022609030) (lf 136352864796792) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 35737416622121) (lf 84670381948954) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586587) (lf 8781541976481743814682) (lf 6107586587) (lf 6107586587)) (lf 70926889492541)) (node (node (lf 1253401) (lf 6420241642551826022428) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1062958375723958342) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 891809490222497840) (lf 6510338129) (lf 6510338129)) (lf 141304358969569)) (node (node (lf 6510092313) (lf 9150593959243499175976) (lf 6510092313) (lf 6510092313)) (node (lf 4228341807) (lf 8707601867903835865096) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 999907975907491910) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 101716705222793) (lf 9372081002112122585152) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 8117360102938608271372) (lf 6376005711) (lf 6376005711)) (lf 8657707057) (lf 3375481))) (node (node (node (lf 13892837521) (lf 7895963151853741735960) (lf 13892837521) (lf 13892837521)) (node (lf 864788446912512144) (lf 135800692736036) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 68725718556701) (lf 7305703376888051138596) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653501)) (node (node (lf 10404368998033204142098) (lf 9297996768450533867548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 135805524607056) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101313244) (lf 8707863098672456384560) (lf 15101313244) (lf 15101313244)) (lf 3326211)) (node (node (lf 29140078370853) (lf 8486367059599694495788) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575997) (lf 8707709954294892953608) (lf 8657575997) (lf 8657575997)) (node (lf 8389500973) (lf 1153043558988234832) (lf 8389500973) (lf 8389500973)) (lf 3227975)) (node (node (lf 3288702989) (lf 806221308240166920) (lf 3288702989) (lf 3288702989)) (node (lf 14698586323) (lf 891789699013197836) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 138548129792067))))) (node (node (node (node (node (lf 286725) (lf 1144037459110920259) (lf 286725) (lf 286725)) (node (lf 4094009357) (lf 806241099449761800) (lf 4094009357) (lf 4094009357)) (node (lf 1744981) (lf 999876089399083020) (lf 1744981) (lf 1744981)) (lf 8121131061)) (node (node (lf 113261375783046) (lf 8264916047727113371672) (lf 113261375783046) (lf 113261375783046)) (node (lf 417811) (lf 1112497971423395888) (lf 417811) (lf 417811)) (node (lf 12839492374438441811996) (lf 8707655926492527198244) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 1008916278163537948) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 140749501890640) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181492323) (lf 1153018270220877872) (lf 7181492323) (lf 7181492323)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 7896161321232462676012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728441) (lf 8191246156226359771144) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127590573) (lf 1153051255569743952) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 1105927) (lf 810740301567524904) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 806229005090111500) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631447) (lf 1152998479011577868) (lf 122609976631447) (lf 122609976631447)) (lf 974935)) (node (node (lf 10537345171) (lf 1008916277895102488) (lf 10537345171) (lf 10537345171)) (node (lf 16443154597) (lf 891816092325429308) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424664186958) (lf 999889283538616356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887647)) (node (node (lf 6241624093) (lf 9371954882630858309662) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810925) (lf 1071986465699643500) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789605) (lf 1153024867290447932) (lf 15369789605) (lf 15369789605)) (lf 3490079)) (node (node (lf 3154452519) (lf 9298023803242437673012) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 8707863076682223829000) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 3195229))) (node (node (node (lf 1188972292462395396) (lf 1008908580776837178) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7449485359) (lf 98415686778892) (lf 7449485359) (lf 7449485359)) (node (lf 8120868889) (lf 8781442897289941483546) (lf 8120868889) (lf 8120868889)) (lf 17114833147)) (node (node (lf 5838659603) (lf 8264852999531353325596) (lf 5838659603) (lf 5838659603)) (node (lf 2023575) (lf 1153057306910392380) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 7305757426680649449520) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658083905)) (node (node (lf 6375858207) (lf 1008916278968844328) (lf 6375858207) (lf 6375858207)) (node (lf 139100905906333) (lf 8191047997842755108872) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720617126) (lf 990900775847329862) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260715)) (node (node (lf 31338833158153) (lf 8486466149786613104704) (lf 31338833158153) (lf 31338833158153)) (node (lf 876623) (lf 7305649320498383061004) (lf 876623) (lf 876623)) (lf 8657952817) (lf 3195245))) (node (node (node (lf 147337511018500) (lf 1117015862554853472) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524526761) (lf 1071955127940530202) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853147) (lf 1071941381092147226) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419772)) (node (node (lf 204809) (lf 8264916049926136627228) (lf 204809) (lf 204809)) (node (lf 16711622825) (lf 120954265763920) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 999895880608383024) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 1297089473536049176) (lf 9150620980841263448104) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575599) (lf 8117360100739585015816) (lf 12953575599) (lf 12953575599)) (node (lf 876643) (lf 1153030364848783430) (lf 876643) (lf 876643)) (lf 3178813)) (node (node (lf 828759099802173576) (lf 8265105231896812109908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14966972615) (lf 9445525676248111906828) (lf 14966972615) (lf 14966972615)) (lf 2056437) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 1008889889079164952) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 1112497968739041288) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 1152998479011381260) (lf 14832804051) (lf 14832804051)) (lf 16980582645)) (node (node (lf 11879456909) (lf 7084360455804573614104) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 135801497845808) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 846766895268331556) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513899808129212)) (node (node (lf 981886983952629915) (lf 8486511165991677591580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504365) (lf 135804450832476) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772475619) (lf 891816085681651772) (lf 15772475619) (lf 15772475619)) (lf 3178765)) (node (node (lf 125905424130211) (lf 9150548925446248644652) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231151800) (lf 990866690986868744) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135037413930598572) (lf 8781650099156684619868) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342667))) (node (node (node (lf 1122439) (lf 1008898685172187176) (lf 1122439) (lf 1122439)) (node (lf 130304812884133) (lf 806241099718197260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 6493992588950267789338) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023639)) (node (node (lf 14295474323) (lf 8265096191712208519192) (lf 14295474323) (lf 14295474323)) (node (lf 1564857) (lf 103362079621180) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 1153011673150914596) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099734106334)) (node (node (lf 14832345243) (lf 8264925063722461151272) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 630578719991365640) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16443547813) (lf 8781641074365243818044) (lf 16443547813) (lf 16443547813)) (lf 3244321)) (node (node (lf 11745419427) (lf 9298167918430513791028) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504384708614) (lf 1152996279988322312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1076488969238724782) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 963875883037933632) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819243183) (lf 1071955127001006092) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248956256280) (lf 846761399320805402) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 17114816747)) (node (node (lf 14429659287) (lf 900812294920142876) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 135802974240838) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 846773493948710960) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658067521)) (node (node (lf 14966579355) (lf 8265096200508301541416) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401632412) (lf 6493992579054663139336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274537) (lf 1071965570347958342) (lf 7047274537) (lf 7047274537)) (lf 3440943)) (node (node (lf 89464347826477860678582308) (lf 8412724209487914467392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1486246157188972610) (lf 738667311682322444) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7315726385) (lf 3457393))) (node (node (node (lf 94568470151309) (lf 1144050654458658936) (lf 94568470151309) (lf 94568470151309)) (node (lf 106114751766697) (lf 1112497970618089508) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569883) (lf 8781641055673546145818) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 101165338640520) (lf 8264925057125391384604) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094124059) (lf 6979977267) (lf 4094124059) (lf 4094124059)) (node (lf 6510321745) (lf 1153018270220681264) (lf 6510321745) (lf 6510321745)) (lf 1157564758855778496)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 8781442887394336833544) (lf 12819325087) (lf 12819325087)) (node (lf 16846266603) (lf 120953259130960) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 1342130966160048162) (lf 9150593984532266614870) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1827023) (lf 8191201122429109239820) (lf 1827023) (lf 1827023)) (lf 2056439) (lf 3441021)))) (node (node (node (node (lf 9518817198302440767492) (lf 864776900026302492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926672416781) (lf 990890333439754248) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 8781641047976964751372) (lf 16443482325) (lf 16443482325)) (lf 16980549861)) (node (node (lf 1204243) (lf 7084387477402337886232) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 999897535378866224) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103053717661) (lf 9445579732637779984420) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 1946378253) (lf 8486529180390187106332) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 135804585050206) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 8707755018878469062716) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 125905692598437) (lf 9372062976718496792620) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 1071931485487497224) (lf 581699) (lf 581699)) (node (lf 8523735143) (lf 1153042459476688988) (lf 8523735143) (lf 8523735143)) (lf 3260753))) (node (node (node (lf 1237127) (lf 109962706681900) (lf 1237127) (lf 1237127)) (node (lf 1062952877965025444) (lf 891811141905858572) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510272597) (lf 8707601877799440515098) (lf 6510272597) (lf 6510272597)) (lf 140754200477940)) (node (node (lf 14295670937) (lf 9150548914451132366872) (lf 14295670937) (lf 14295670937)) (node (lf 1564851) (lf 1112511166368432188) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 8781641061171104284708) (lf 123710025162911) (lf 123710025162911)) (lf 9408965512754617893054)) (node (node (lf 12684861581) (lf 900825489865179176) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021045) (lf 8707493781512778776584) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029808365639) (lf 8781650081564498575420) (lf 61029808365639) (lf 61029808365639)) (lf 3195173)) (node (node (lf 15503515783) (lf 1008916280176803898) (lf 15503515783) (lf 15503515783)) (node (lf 963883583378350214) (lf 6936669403027247153164) (lf 963883583378350214) (lf 963883583378350214)) (lf 7449976937) (lf 3277151))) (node (node (node (lf 110512261177481) (lf 1135012668878323776) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583343) (lf 891811142845382682) (lf 16040583343) (lf 16040583343)) (node (lf 8255152219) (lf 8117459189826991996954) (lf 8255152219) (lf 8255152219)) (lf 16846119099)) (node (node (lf 14429708439) (lf 8486258964412544385052) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1112511167039520838) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 891809488611885104) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 999903581552459926) (lf 8486466136592473571368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8117306057544056471560) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738601) (lf 8707854103567829532742) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 101716705222821) (lf 9371954901322555981888) (lf 101716705222821) (lf 101716705222821)) (node (lf 15705260238) (lf 6936768482219049484300) (lf 15705260238) (lf 15705260238)) (lf 8657903697) (lf 3424627))) (node (node (node (lf 10671497351) (lf 6346436649659320827928) (lf 10671497351) (lf 10671497351)) (node (lf 864788446912544936) (lf 135800692539428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057749) (lf 1071941381092343834) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 32437673615379) (lf 9297969746852769595420) (lf 32437673615379) (lf 32437673615379)) (node (lf 105016045559963) (lf 129749620490291) (lf 105016045559963) (lf 105016045559963)) (node (lf 1056865) (lf 8781641067768174051376) (lf 1056865) (lf 1056865)) (lf 3227907)) (node (node (lf 15235080355) (lf 9297996777246626889772) (lf 15235080355) (lf 15235080355)) (node (lf 17114325151) (lf 8117414143935113560072) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 122052770775120) (lf 1941613) (lf 1941613)) (lf 3547567)) (node (node (lf 1417261) (lf 9372081019704308629600) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 891789697402585100) (lf 5839167571) (lf 5839167571)) (lf 2056403) (lf 3441023)))) (node (node (node (node (lf 10872832134) (lf 1116978479159509020) (lf 10872832134) (lf 10872832134)) (node (lf 59927477723149) (lf 135798813687816) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054855) (lf 8781650055176219508748) (lf 6376054855) (lf 6376054855)) (lf 16443416757)) (node (node (lf 1269907) (lf 7896071238244798824472) (lf 1269907) (lf 1269907)) (node (lf 134702591025317) (lf 1112518862144634928) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135028616763703452) (lf 891802893152731172) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 115457138711701987074490430)) (node (node (lf 51129237069837) (lf 963880282023968798) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 130853897093224) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678076773038304280612) (lf 999902477678149692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195163)) (node (node (lf 1026915284316102818) (lf 8264979113515059462196) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1736904) (lf 8707854069482969071624) (lf 1736904) (lf 1736904)) (node (lf 69826438291503) (lf 8781713150650979549278) (lf 69826438291503) (lf 69826438291503)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 1008901983707070510) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 76973800554508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272537) (lf 792718202181648410) (lf 6510272537) (lf 6510272537)) (lf 140754200477880)) (node (node (lf 116560313385106) (lf 9298167903037351002136) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564823) (lf 1062952874139287612) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 1062939679261524004) (lf 140202699612375) (lf 140202699612375)) (lf 8658083961)) (node (node (lf 990895282651873420) (lf 8412580081105698816040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557073053) (lf 6936669400828223897608) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143297191) (lf 1153024867290644540) (lf 131407143297191) (lf 131407143297191)) (lf 3375401)) (node (node (lf 26940786663433) (lf 7896161332227578953792) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 693631315408535564) (lf 13490512009) (lf 13490512009)) (lf 8657952873) (lf 3375461))) (node (node (node (lf 900812294115631238) (lf 1035944472192270420) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288719401) (lf 135800021450778) (lf 3288719401) (lf 3288719401)) (node (lf 8255135771) (lf 990876586591518746) (lf 8255135771) (lf 8255135771)) (lf 70926889361469)) (node (node (lf 1677910025) (lf 6641602571436743295004) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 1071965574978715718) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 8707755012281399296048) (lf 8657838175) (lf 8657838175)) (lf 141304358772929)) (node (node (lf 1297071879068287000) (lf 9298167911833444024360) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (node (lf 7315742819) (lf 8707863110767084290118) (lf 7315742819) (lf 7315742819)) (lf 3424567)) (node (node (lf 6789194545579406164104) (lf 1008923977697722454) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 8191147079233580695564) (lf 7449747535) (lf 7449747535)) (lf 13577380159482921549872) (lf 3408249))) (node (node (node (lf 11745353863) (lf 8264898033328603856920) (lf 11745353863) (lf 11745353863)) (node (lf 864788446778294416) (lf 1112519960850972708) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12839492374438441861204) (lf 792723699739787300) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224522429)) (node (node (lf 10404369013426501156891) (lf 8265006121918684200988) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9224227824150620029082) (lf 130849266335795) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 8781650074967428808752) (lf 140752589668572) (lf 140752589668572)) (lf 3350935)) (node (node (lf 55528894308389) (lf 9150449846254446313516) (lf 55528894308389) (lf 55528894308389)) (node (lf 8657575993) (lf 8781496930589865377800) (lf 8657575993) (lf 8657575993)) (node (lf 13429788191944845590572) (lf 129749620686928) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260743)) (node (node (lf 7315267629) (lf 1112466082901360648) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 8707754992490189996044) (lf 14698602707) (lf 14698602707)) (lf 1728691) (lf 1008892084880957468))))) (node (node (node (node (node (lf 548869) (lf 774702708455473176) (lf 548869) (lf 548869)) (node (lf 7315365933) (lf 1112485874110955528) (lf 7315365933) (lf 7315365933)) (node (lf 6241820755) (lf 76972793921548) (lf 6241820755) (lf 6241820755)) (lf 8389566517)) (node (node (lf 113261375897744) (lf 9150359763266782461976) (lf 113261375897744) (lf 113261375897744)) (node (lf 1482931) (lf 96762392371248) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 8781442902787499622436) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 1117002669220626460) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026797) (lf 140754065293392) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 8781713125362212110384) (lf 15504023779) (lf 15504023779)) (lf 3260681)) (node (node (lf 88255274414894044026257412) (lf 8265096202707324796972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 891787499989942280) (lf 141300197728433) (lf 141300197728433)) (node (lf 138554371817700) (lf 1153052355081388112) (lf 138554371817700) (lf 138554371817700)) (lf 3244363))) (node (node (node (lf 1543577607) (lf 837761899331797032) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 1112473779751305228) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211661586583) (lf 8781713105571002810380) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 12147957907) (lf 1035937875659374616) (lf 12147957907) (lf 12147957907)) (node (lf 9002857885867424759972) (lf 1112497972228702268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105784551419033653416149022) (lf 90166933454884) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615)) (node (node (lf 51131384569869) (lf 6862963506918730334248) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 1112519965682810988) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 8191345264005464424508) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 6912548903) (lf 1008916279774150708) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504854511682) (lf 8781650052977196253192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 140203773255855) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 1116994971833925690) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449600047) (lf 76973800751116) (lf 7449600047) (lf 7449600047)) (node (lf 8120967193) (lf 9445525683944693301274) (lf 8120967193) (lf 8120967193)) (lf 16980599019)) (node (node (lf 10268893331) (lf 6346436651858344083484) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 108857020432435) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 846773492338098224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658067577)) (node (node (lf 10551960982613777399830) (lf 1026930677478359080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084401006900703232156) (lf 693629116385280008) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7047274597) (lf 999907975236288582) (lf 7047274597) (lf 7047274597)) (lf 3309867)) (node (node (lf 57727112224777) (lf 9150548936441364922432) (lf 57727112224777) (lf 57727112224777)) (node (lf 745539) (lf 738667310071709708) (lf 745539) (lf 745539)) (lf 7449747505) (lf 3309933))) (node (node (node (lf 147337511141389) (lf 1135030261064368224) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318524526737) (lf 1112519960179884058) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070931) (lf 1153006175592775706) (lf 14967070931) (lf 14967070931)) (lf 141304224768237)) (node (node (lf 466969) (lf 9150359765465805717532) (lf 466969) (lf 466969)) (node (lf 16711622809) (lf 135804450734160) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 96764003221552) (lf 6510321745) (lf 6510321745)) (lf 1157564759124410592)) (node (node (lf 1297089473536032792) (lf 6862999537914772619308) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575583) (lf 8191147077034557440008) (lf 12953575583) (lf 12953575583)) (node (lf 1007723) (lf 8781713137456840015942) (lf 1007723) (lf 1007723)) (lf 3309885)) (node (node (lf 828759099802157192) (lf 9150548947436481200212) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16040714439) (lf 7305757406889440149516) (lf 16040714439) (lf 16040714439)) (lf 2007267) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 1116976280136253464) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 98415418146824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 8191345237617185357836) (lf 1745107) (lf 1745107)) (lf 16712114405)) (node (node (lf 11879456905) (lf 900818891721572376) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 990890336124108848) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 8191201135623248773156) (lf 139103322218709) (lf 139103322218709)) (lf 9335178535360133824700)) (node (node (lf 981886983818403986) (lf 9150593952646429409308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504349) (lf 1071977669606621276) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 8117459208518689669180) (lf 15504007331) (lf 15504007331)) (lf 3195149)) (node (node (lf 99517413499043) (lf 9150593961442522431532) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231151792) (lf 999873890375827464) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 138554371768492) (lf 9445732885811436437596) (lf 138554371768492) (lf 138554371768492)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 1134999474738790440) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1112485874379390988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 7305649328194964455450) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658034793)) (node (node (lf 14295670931) (lf 9150539907251877609496) (lf 14295670931) (lf 14295670931)) (node (lf 1515687) (lf 135802303152188) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 8191345250811324891172) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099734106302)) (node (node (lf 103914386186381) (lf 7084360464600666636328) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 8117197971152999383048) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099008066820260004) (lf 9445723861019995635772) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277089)) (node (node (lf 15503515811) (lf 7896071256936496496698) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8781713103371979554824) (lf 127008023060679) (lf 127008023060679)) (lf 1144045712696787118) (lf 3162463))) (node (node (node (lf 110510650499207) (lf 1008911879311720512) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458762415) (lf 1112519959240359948) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 8707709964190497603610) (lf 1794139) (lf 1794139)) (lf 17114816731)) (node (node (lf 10671546515) (lf 7822176177757792567324) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 990900781685899334) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 8707709976285125509168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658034785)) (node (node (lf 122608365592731) (lf 9150539916047970631720) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 6936714436824497684488) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500754985) (lf 1153030364848586822) (lf 66527500754985) (lf 66527500754985)) (lf 3211569)) (node (node (lf 97318121824421) (lf 8486511185782886891584) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 8707601870102859120652) (lf 1794255) (lf 1794255)) (lf 8657936465) (lf 3482023))) (node (node (node (lf 10470162573) (lf 6346382606463792283672) (lf 10470162573) (lf 10470162573)) (node (lf 97318390276241) (lf 90165322604580) (lf 97318390276241) (lf 97318390276241)) (node (lf 16846119067) (lf 999883786651680794) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 4228341787) (lf 12013338704) (lf 4228341787) (lf 4228341787)) (node (lf 8657838173) (lf 8191345257408394657840) (lf 8657838173) (lf 8657838173)) (lf 1157563659344150720)) (node (node (lf 811043) (lf 7084387488397454164012) (lf 811043) (lf 811043)) (node (lf 17114325179) (lf 9445525674049088651272) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 1062970465587003472) (lf 16040943843) (lf 16040943843)) (lf 3375425)) (node (node (lf 1342130966965370924) (lf 9150621006130030886998) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1958095) (lf 846753702739410956) (lf 1958095) (lf 1958095)) (lf 2023651) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 954848892573876252) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 1112510063367127048) (lf 33538124849165) (lf 33538124849165)) (node (lf 2007253) (lf 9445723834631716569100) (lf 2007253) (lf 2007253)) (lf 16980549845)) (node (node (lf 1812127763) (lf 900822190256504856) (lf 1812127763) (lf 1812127763)) (node (lf 11363716799950764785700) (lf 98418102698032) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1135030266232520916) (lf 891802891542118436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 115457138711704186634747998)) (node (node (lf 4093878299) (lf 9150611967044938924060) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977645) (lf 1071978769118249054) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731139264549) (lf 8781541995173441486908) (lf 57731139264549) (lf 57731139264549)) (lf 3326221)) (node (node (lf 125906229469349) (lf 1008916279371497518) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 1152996279988125704) (lf 680003) (lf 680003)) (node (lf 7449927727) (lf 8781713149551467921500) (lf 7449927727) (lf 7449927727)) (lf 3293521))) (node (node (node (lf 1368199) (lf 954857688666898476) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 1112497969007476748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885333) (lf 8781388854094412939290) (lf 8120885333) (lf 8120885333)) (lf 1153058410315284664)) (node (node (lf 14295670941) (lf 9298122867041077215256) (lf 14295670941) (lf 14295670941)) (node (lf 1466535) (lf 103366106349628) (lf 1466535) (lf 1466535)) (node (lf 140202833862863) (lf 9445723847825856102436) (lf 140202833862863) (lf 140202833862863)) (lf 2105473)) (node (node (lf 14832345229) (lf 7822284270745919422504) (lf 14832345229) (lf 14832345229)) (node (lf 103916399599773) (lf 8781280757807751200776) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808136231) (lf 9445732868219250393148) (lf 61029808136231) (lf 61029808136231)) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 8486511182484352008250) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177416278150) (lf 7305604284502109274124) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8657952877) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 1144019868133081152) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 84667764465690) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 891797395594592282) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 14429642887) (lf 9150341751067296202780) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 108863664488518) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 8117459201921619902512) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337)) (node (node (lf 2080612377) (lf 9150548923247225389096) (lf 2080612377) (lf 2080612377)) (node (lf 4362592287) (lf 8191093033839028895752) (lf 4362592287) (lf 4362592287)) (node (lf 8121032745) (lf 8781641079862801956934) (lf 8121032745) (lf 8121032745)) (lf 3424565)) (node (node (lf 97318121808009) (lf 9298276011418640646208) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 7305703363693911605260) (lf 1695823) (lf 1695823)) (lf 8657903665) (lf 3539315))) (node (node (node (lf 11745239175) (lf 900812294651707416) (lf 11745239175) (lf 11745239175)) (node (lf 797232803100295312) (lf 990890335318802468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332555767837) (lf 8781713113267584204826) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719037)) (node (node (lf 50029859659795) (lf 7084387479601361141788) (lf 50029859659795) (lf 50029859659795)) (node (lf 138001394393243) (lf 129754385449040) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838161) (lf 9445723854422925869104) (lf 8657838161) (lf 8657838161)) (lf 3293443)) (node (node (lf 1017911383462019235) (lf 900825490133614636) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 8191201120230085984264) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 1062971565098647632) (lf 68726792478765) (lf 68726792478765)) (lf 3162439)) (node (node (lf 3288703013) (lf 9150621013826612281444) (lf 3288703013) (lf 3288703013)) (node (lf 102157552558725185994768402) (lf 8117459182130410602508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056371) (lf 3506559)))) (node (node (node (node (lf 872488965) (lf 1134992877669023772) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 1062947927477813256) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839052823) (lf 9445732841830971326476) (lf 5839052823) (lf 5839052823)) (lf 991351)) (node (node (lf 1728659) (lf 8265006119719660945432) (lf 1728659) (lf 1728659)) (node (lf 16443187381) (lf 1112519961656279088) (lf 16443187381) (lf 16443187381)) (node (lf 1135030266232471708) (lf 8707755005684329529380) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304358985967)) (node (node (lf 51131384569883) (lf 7896161313535881281566) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 130849870561384) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604255219359170596) (lf 103361072988220) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3277083)) (node (node (lf 1026919682362613922) (lf 9297996781644673400884) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1867976) (lf 8781641045777941495816) (lf 1867976) (lf 1867976)) (node (lf 140203773485287) (lf 1071986461069115496) (lf 140203773485287) (lf 140203773485287)) (lf 3227993))) (node (node (node (lf 1122313) (lf 864790094165835828) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 135799081926668) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 8117360110635189665818) (lf 8120885273) (lf 8120885273)) (lf 2056315)) (node (node (lf 116560313417874) (lf 9371954879332323426328) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023615) (lf 1112518862949941308) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 1071946878650482724) (lf 122610245099679) (lf 122610245099679)) (lf 70927023808609)) (node (node (lf 1302559) (lf 9150449844055423057960) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 7305604282303086018568) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108016365720846534) (lf 8781713131959281877052) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162411)) (node (node (lf 57727112241161) (lf 8265096213702441074752) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490503816) (lf 8707556834106585333772) (lf 13490503816) (lf 13490503816)) (lf 7449944145) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 1008923973939626070) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477615) (lf 98416626303002) (lf 4362477615) (lf 4362477615)) (node (lf 14967087323) (lf 999883785980477466) (lf 14967087323) (lf 14967087323)) (lf 68727329366109)) (node (node (lf 204823) (lf 6862963500321660567580) (lf 204823) (lf 204823)) (node (lf 12953526425) (lf 1112519963132674118) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 8781541988576371720240) (lf 794719) (lf 794719)) (lf 141304224751841)) (node (node (lf 1297089471254331416) (lf 9371954888128416448552) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341855) (lf 6936768480020026228744) (lf 8523341855) (lf 8523341855)) (node (lf 8255283307) (lf 8781650087062056714310) (lf 8255283307) (lf 8255283307)) (lf 3473719)) (node (node (lf 828759099802173604) (lf 1117010368754810966) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989319) (lf 792710507210866700) (lf 6375989319) (lf 6375989319)) (lf 1007733) (lf 3424633))) (node (node (node (lf 13892968607) (lf 9150341748868272947224) (lf 13892968607) (lf 13892968607)) (node (lf 434227) (lf 846775148047990832) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 8117360116132747804708) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527069)) (node (node (lf 10404369013426366930962) (lf 9298023790048298139676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126003273486450842) (lf 130853897093200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17181712606) (lf 9445732861622180626480) (lf 17181712606) (lf 17181712606)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 9298023798844391161900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575985) (lf 9445579717244617195528) (lf 8657575985) (lf 8657575985)) (node (lf 139104127639781) (lf 130849266532432) (lf 139104127639781) (lf 139104127639781)) (lf 3293511)) (node (node (lf 4094009381) (lf 806229004821676040) (lf 4094009381) (lf 4094009381)) (node (lf 14430134419) (lf 8781541968785162420236) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 1008900880973979692))))))
set_option maxRecDepth 524288 in
private def p32449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eee1768c668e4b0bb462e463f80d625fa061c13d01de11ac04e8e47099e044414482fb0bea18fc21780c305620e2c48d898106be188434b81470fee1eec392404987b201247568b92809300ac07281670e5e1f2c3838049039235f2775ce5118cd3ba67288c649dcf003c0f84ee5800a07c2771c11717711d9619680fd1b6e1d92750c6571d4139963528e59098a05443168e649dc30f841ec8e4f18153b2e3528eca9dbf1f2c3834edd880a13ac23f4edb83923b66072804a9daf050c76ac4df1da703940af4ed188fe3b3e73387909d9b05347264ecb8dd61b9c170838b02a6095426583d30b5d3b2611c89788097012c00080489d8f36b416f8ec5857a0e2a754cea9092d3b0e208840b1d453b0620984969d7f1c4c73481668d43391c263842f01a21a8275ec6eb0dce0b841c546a19c8e131c265842f0d420ae406b85ff07aa144400e488d911a0c4444a4ebb8352095a75cc0171d6f044475ac28905f53ace38d87e30e513ac627c845f1d413abe016808b01093ab6045875c9d571db439846778e561f9438e86769d531054753c40d1d4b3a8c1ea4e178c5a385a751c5710ade17fa750c13709353a7e6a586631a893a761bc81629d371d1438f80fc9d3339641c78e97847220ca74ac19f1d270a6c1634e9184722382747ce8d1a9a0f8c6a34e8d87ba0f6c6af47dd88be39643ee84ca9d17036c05d46ab8d56132a744c6a50b5d3a1e306868e9d0b185c2ff4e838c960bea740c4eb090139fe16f838a8e7f0bb4730832d0e7e1f8c3b24e7d89ae1202730c3c51cc139ee07582c69cf308fc0f64e77822e314a73ac405090539ce0458b80976f39cc0a68bb69ce7044c7268bb69ce3084c1088bfc9cdf1db438b4e6d8236019a3e3c3c3022a1f1a732c6a508be04dc27c84991cca1312735c69f0b5d39a63e5872e976f048408b8bb69ccf1f943d24e65881a10ba731c62d085d398617681ee9cbf021c0448e5d805a024a72cc45f0d4a396272dc45f1cb313e42654e5783f207f468a4e55805a022c0414e53824a1202728c09d0d21393e09080669c9b0274235810a9c97124c4bf806b10a9392600f80649c8f18b431484ce9c8b18b431484c486e7054c1b980889c870adc2fd85409c83076402f4e3f80c61c3438787e30fca1c6c38180fb0012011271ec01f00891c7e3e5871e8cef0bb407e466b8cd619dc2ff4e1b80660ef41db47c78f861f1c3f187b70e361c5470d4e3b9c621eaa71cc28d051600723a8c7b70ea138de35286e69c6b1e643d683f3078611fa6c7ce351c6e136c2738d8e9c6f38d46b984d31af538d626e84f109d235aa719c413073938c63db87c6899b0b8c07644c9899a0f3c26447cf81a210b2358c62906de1f3a17cc6290d610a9e1448333054e0be40c78e2f813a0072712c2891c4938b60b58db48f1b1e341e64e2b80ca38a61f98e278e2e1db43cc4e2586da0be231cc6270c71388e02287058fb21c123e2c7e50f8937163138dc48ee31dc41494e2185ce371270fc123187d0bce14082f29c3b1fc43f74e1b80c6000c07d4e199b6e1c3270bc3f9085d38563d787e30f1d1d5e3f087568ec71fc43b147558eaa0a4a709c62705ca37126dfc5db0ba217146c1473d86e616b20e6c1cd055236fc39e429384fe0a4a708c6290c8a1ab23efc7730fc21f7a707cc83192208445e64e0d8c2a1a2a3e8c2890fa11f7632286888eab1d543ee4e0b82be38263878e078fca1caa702cc69022a30423e8c36305f118de313861305b618da37fc6ff0fa21782701c5070a851dc63b887558fd61d523e7c6510d611d6637f875905511efe3f887be8f9b1f3c3e64e01850e0a9a6ffc20104062f826fecc8504122f0a220c887088222020dbc171036d1a46232810a8d1b1a442f2868c9bf7232c497830f126137e6144864b05fd37de31680cd07f210b26fac6270c1e22ba6f9c6150d1e17cc2974df185120be26f7c6170d1d252e1548dbf0edd24fe313894a926f18ac0d7850f0a810e4e49f8939086e24da1c7c393055a0e3a6dcc3cd00d236e43c14ded855a0aec0f14deb813a042a6f4c2e303c9379e059806e9bcb0e241c182c69bc708bc038475d826e01ba31ec2e10c791d3612482a90e9a1f843ae4de1844201c245ac0cd01d9079e0d5854483c3078415781e6915f0b9431d48ad915a22bc45a84351175253e173863c92970b9c31d48b39166255c4ad8435129d22ce4598953086e2532459c43b0882252a456c8ab116610dc45648ab887611044554ddf8366141c2a04ddd8c1e18d23a7c70f0fca1d3a6d8c083010a017402d80d506e20b8c6d84ddb8fc61cfa37ec6fd0f01376638987a98f961ea26ebc5691bae05dc2a1852b0b520e8c2c3864f0c2e0fec2ff4dd7835e06b42d64dd58c2a17fa6e9c021038e011237cc6f90e8d1ce63db87389ba3119c2ff4dcf8fca1d026e6c46b07a936d60118db500c9372e0e08dc9805601126e3c563048a07b26e2c60d0c71370e3f587d28eef1f8c3bb4dc18e6a1f943814dbf8fe21d626dec1d700b936ee39f8db98fc61c326dbc7e30e3536d60c187110e6f1f6439b40a5814a00726d9c3eb0b6136c631581ab058d36be1f78088831b063400e4dad85be03b24b2c5470aa6259228ec1ab0a81140e2a385030a3936ae066842c9b5300ec1dd4da785960c141c04da58a0614e20c5c18b0039) (ReplayFast.packedGroup 6 0x1e945c046d98106005c04382550d4a3b2c265846905f637bc1c582df05aa02f2061c3d70d421a940fc859107e21adc024825906f2030a350c73107e23c8c1f08d711b0604941bc82130cc61a8436c8d711b06198c1bc812507ae39543ee46a187c2360c6b88663042604941e186a11dc11cc61ec86688187128411c8813027a0534043825501850fc602483d707e21cc472c814d0fee044c03788c382423b8a3fbc73103f20f5c72c825909f23b2c02481530eba1fda41bc6f90e411fde12c823906f2204c4198839092a0e2c16f88370886201a398c73107c20fc46c183e11e491d8615487750ec11cc61f884f904b20f5c7918e5903f23b2c09f814d0cae39dc79643f189f201241eb83d90ba60fc47918e5902a605346f88c590c070bb442242fb8dd63a1c3764049809209641eb86031ad20f641f0870f06f207e433b8717024a0e3c346897f05f601ac47f47178cba198c6c246779ade17446b942fb871e024c17d814d1d210bee016838f1cbe095411c88e1027a11ac04e801d02220a2c17d86a90a02132a301c0490e2e0f643018bb7029a1fda301c97d1302134438b81f900920f0c301808b0cee0de4461813f0e62231e0b1873f0901230e1bc87ee8cef1a941ec81f907861a741bc8731027e053433181630cee318a38ec7e50e391fbe1ec83c30e6212043d587b70ece0cb43d282e912361f6e2358741813a0442398c3d9171a1d04072825d02ce1cbe02586fd9dbe1cba34ec1f906f21bf411f869c8dfb0f641eb83c1011216bc2d8802507a614c426784190e62198c37e8b928e632e3437ec0e502ce0eb437e87308d3b0f641e287410cc61a745c9474187b20f145c6869d805603940b3872b0e5e1f943e587410e0e3bd2301c1f9009209640498603029a01e409e823911b60974463805511c5180e4c0871712fa07e435283e10d6e0124250825907ae397c12a82390c060de406188e90dc62382301c25904721adc25083790186230c47588e10c420d7c34e86e507161fbc47382c905ba1fc430188c70fb6155c318498192fa1a94024825907ae3b2c4c0815100f216bc2d883d30ae218ac77f84c4976f049408b8c5c93030f5c024897d04b23b2c35284cb09920f4c23384690c5a3c34347860d0dda0e2c158842e92fb3c9c38b47dd972a1e961e184eb0fb91e060b3873f9c0e1e9238bc04907ae0f0c79186a51cae19a474f8d4506f2049438b8e730e7e1e0426584d10fbb12043d280e50fca1cac0b34781827e0534796473f87ae0f4c23585af0e7e314a38bc1251cae0f0c5fa80670d431c5c3b687ad1d0119a62e9863f8bb2358217ec6150745012622f86a11ad20f640248113022e0bf40a6878085fb3bac2e88deb18c5012633486a104b20e3c6b483d905fa13441bc80490ba217346c042fd87b20f8438781f906f2117c1eb863f0cae0bf409f814d0d56045c3c0cc630ba2319a355c1f90d56174472746ab98ce1eec3b242fd88be1aac26587dd0d5217ac30b860d093204c403582fd12f225f44b786cf0f7518fe750863e8e1f36fc6c346a18cd2117c1eb84f91cca19a479183d907c2360c10986a10226045c632814d1dd11a861ec83e106f20f5c75886570d421b6609f814d1dda3192350c6751cb61b64350813711c11a8622f84f9098e01ac24c83f90d4119a633483d90f021c3c090874798121744606470f8cd20f643c0837904b20e3c0fc83d7130213445db85d11812019c38a870f0f6e1f943a3872b1d3a04fc72f823f04722384730812d18c52ede1bc8259071e07e41eb8c0d00ce1c5438787b70fca1d1c3958e9d027e397c11f823911c239840968c66930309643c0838f1e5219a41ec81f9176e36141bc8e710d861b2c367823912fe26044be86a90c1a1a22738c37904b23b225dbc2590f023ca433483d903f2117c1eb85d1181a019c1bc87150f6e1d9c5db832d0f760f540a684cb0b46397a5dbc6571d811e06794866903f2117c12c83d709f21a9472c8ecb1e56131409f814d02a201e432b86750b6214c45db87809c9f3bb46314bb78c5a044c77d84988f030f641bc87811c9e3bb45dc47818e2a1c5c386870f0f6e1db43f187e50ece1e0438d872b065e057414780db0c5a10641ec83c30782385c1d6800901f602f452c809f1d4519a67948259176e39c46b4823909f20f5c6b48e59029a04fc12c8ecb0cae19a47858f2d0ba60fc462c82ed12e53cb662983791dd935a67968d4b0bb635a2796c5d10ba6353a795c6a51cb201e42d74f299e463c9e1ec83e11b063c962e68d7e9e473c8c6a583dd1acd3c8e2dd85d31a993c56235814d1e293c866258bb502322faa625c1150246312a78fc1c900953c763818f1b8fca1c3a78cc19503c13bbe00f8eee9e133c240314ec188be3b0278bc44309053c560858f13802e020a39fc23f0e7d3c4632782f89c7f007c71f4f0f805a0162786c6a704aa16ba785c28906da0bf2784c70f0fca3c1e3818f0581ca010a781c121022e04945dd4eff9dfe1a3a780c5f30ae2150c2d94eff8bd210ba31fc63f09353a4609e8e909dfb0a2417e4efb87f2105421782b91d493be614780bc9def0fe42ff4ef583da00140214ef380e208d4778c1d901d60162777c1c91b911f4e3e985e09ddb0bb43b2c3c30ec93b9e77380fe9c9b04a404e80be92370bb45a047f78226045c0928e4d18b9)) (q (ReplayFast.packedGroup 6 0x1a742ff856d07a93d9e3af87b09ecb158c3af4f638bf210b27b0ce030b593d7e1d5854d0e8d3d7604f84029eb7392478e8e3c9eb308040324f57801636d22bfc5210a4e0e6434e849d0afe0f527aac2011c913d4e23685fe9ea33c740324f4f8b0e19fc34e83d49e970dac3c14eef9e963bba7a6c569044616227a5cf1d1c913d262958da49e8f04fc7a2c3ef1ca9250e20e89429e8719e42c34f41877a3cfe295839e9e7b008c0b580691b76371a79dc6f11e653ce611480709e6f120c79ac6570b0d3cce38680689e6314ac1d14f2f8b5a14c41d54f2d8dde1bb432286b49e570dbc32886b49e53141c2a04f278a2a060c0e38d1e9e4b0fe42164f2383723c5605b81a29e1b1c7c1e64f0b8ad21622780c52b118d3bfe22b80fe9d6311447584efb9cde018a77ac4a71ddb1ed43be4eeb8a4e163430b83a29dd3185c3454ee38a561622770c7770e013b7e37c81ec9d971a942624ec98caa3c2a73cce790109034e06780d300393b0632b857c9d7305ac0f64eb189a611fa6e6c3eb1b993a8630c852e9d3f10141d14e99873a016c6fb83b49d2f14540c14e918176186c0cc82d91c013a3e380877707511bee3c687490df607b4012823f01013a1e74381ec9d1b00c402c4e878e921e323e0c79b0f813a0e2cb83aa9d030fa401c823f011139de0b8801c9ce7115c07e4e71881e17fa735c169030539961e584809cbf149429685fe9cb7183c283852e9c9736dc22b8e4b01f539662278e57880a11fa727cdb708ae03fc725c0110e31390e29983aa9baf075c02c4db185d207c26d3c01f00c5369620983a29157158438c47f1842a39223f5c251010d1c5e38b8cc68f9b0f9c1da42a98f9a0aa23f4c3e9007202223f2c09d01751f8e328836f1d691f860e981db058d1f661f480390105073600f81cc8faf0f3c6eb47d5805a36c23e9c5ed1e011f2e1f78f0c8f6f15c473547af83ee37fa34dc447115518c63118da48a73188c29c44218c4a108230fc61f0c611886310869a8d2f188434b46998c421a621d3c395074d0eb61ca83ac87570e541d5429784fe0a5a148c27f05210a5613f829487530e541d447a186a6369a3c1c2891d050fc63c183f08f3f0fb478a478387b23a323bac3eb1cb102663ba80988e4f1dd4393476d8fc21e0a37dc76d0df51da63b687688e931db43a4473b8eda1cea391c76d0e451d7e3f2875e802b1f9400a47358fca1cd23cdc7eb0fa51e2e3f587e88e971fc43a547678f6e1d9a1b0c7cb06c11e263e587a08deb1f6437a47878fb21e7a3bdc7d90ef50fde3f183f68e331f8c38c46f18fc61bc23c2c7e30f5d17863eb85e08f071f542f043f78f360fda1e6c78907991dae3c383cc8ebf1e141e6475b8f160f3238cc78307990d863b5836085531d7c15446f38eb60aa204cc7190131005637980148df71bec00a46f78dee005237ac6f500291bc637880149c43189c71047cf87fe1f3a701c62b1c05253e313894e9bbb189c6ee463d8c4e18f2457c627115d377e3158dde83cf18ac0f346ad8c521ab2180c28906010bfe14482fe8d6b18a435a46af8c521aba31dc6270c7518d631386348d6718a435945438c56150a29fc62b0a7d1476315851c8a8318ac2a045458c5615120bbc28b02ed36ae3168daa885718b421544338c5a10ca216c62d085910c631684308db30fbc36c4e3b8be2390a3dac7cb0f69381e14d80b89b87104429683a29ad30f9c1ea469d88c61a724c0c41d079a0ea43c287e50ef125f61e78498836f092c0db48db84960b1a463c3bf073d215e1f782510b5900c60178030902b082403242d3877e38ca018c031058d073671e804305a607323fbc20900d11fbe10480668e171db438547dd8c8e1a2630a86888f4b0f0c3b2c66309011d1e0158e3c8e6303942758166818700ac78240498092030c38dcd210e2f173468f470f855217846e1875a81870f642e98d1480930124061842f07be352c2e68d488db300dc12980848d57185434746a182920b1a34ec4610bfd19de00780fe885f35dc2e68d7487e33a3c1ef83e11af1030e1ec83db0ba63572024c049018635a41ec83f1024204943a3875d0ced0fc60618d6907b20f84387837904b20e3c024842f07e21a740fc837904b20e3c1eb86a1029a3c540988e988d430de422f83d703f2096441988150472392c265813f0d550fc61ec83e10e1e0de412c838f07e21a76346885487e30de41eb83f1027e0534355442f818635a41ec83e10e1e09641c7804907ae1c5c33b845f0d3a1a840a680870106133c7238255006a10bc2fa8eb88d430f5c1ec83e10e1e1c5c33b845f06f2215c1ea86bb0ae22c143dd82ff10851a761ec87170cee117c1f0870f03f20de412c838f07ae0fc425d8ea11d2d0fc622f80870b460f52061c04907ae0fc439880c302263c545db40c38e6207e41f883c3018604fc0a686a109a20de436c88c70d391b661bc83c30db20bb407e871b0fc61ca40b146d998ba198c63146a187e21cc435081f9018604fc0a683d704b23b2c32b83790d3a054c02486d909d6213c1c582df05ba3c3a36cc0490e621a840fc83d7018604fc0a9814d04b23b2c32b83f106f21a746f886d88e4b38ec2be46d989d61e9448d88448d3b317439287648187030c1eb86a10d4a1cc41f8804904b21b6426883d71caa07e41bc87dd0d3a1fba3eece9f1a8a) (ReplayFast.packedGroup 6 0x52403d8431083a20627fbc3ef1a460fb468e83d7072a2fa40cb84591feb008c10085631b713fce1638ff181d63c3a462c4fb1a1a347420e84df189204f40a18909118a3fb606a84309f8f065c0b58be9032e008c3ac802d011e021410080691b763f1a703c6150a5d0eb60758e06832f3fb45578aab0eb232340cb83e9075a331c68f85cd1e7e34827f7c3e30e313fb63ac83bd032d0eb6016808f075a241a7f5c09d003a05c4163814b049a02027f4c11508b2050c7f3c4a70f621ecc38e877b01f63f9600483a884b7020c12d8084832f065c6464fd5811211bc7d8c36b1d693e5e1298255058d3b762068f7a9baf1c343bb87150df2390c0058dc69b7b050c0b14907805a023c6eb49018872057a46dc15102a60b1a1d6c083010a03ac074825b86e2236a0cbcd0d072a1d640168be9075a346c091825b1e7e34840cb8901198e08540248067013a1c3400e816912073ec42b08719089e1144088814d1a392406016808f1b79065e1d68d1b04b63cfc6908be90246312409e8fe508ae019c38987a91dba1d6401683a10a5a065c074893f120e238c48084370322240c00e8e8b87fe398a0cbc3a100be065c0604e79880a3ac212dc3ad1a3634343ac802d15562abc73c8e8b000a3e5c04e801d02e6096c29583a3081e105c7bd8f9b8bfe11bc1ea425b9a3613ac5f481230eb200b469082090ac2019c38a87130df239a412d4f979d1600041d68d1b09d6347c5f481231a1a312422b8f970a560e8c202847f0f461eb43bb8e6f1c863e6c0334f97875a346c6248457027a2fa474580030002343473c84eb1a3e048c5558aaf1a423f94033870d0e263e5c6db87a91f9211fc68e84051fa93f961048be89f2f348422b84eb17d2048c6868759005a1c343898db70eee1ea47e480fb1c8611fc2408d1d027e348c32c80890106082412882391a4a014c7cb886e9d1734341d68d1b1cf213ac5f4812315562abc03187130f523a2c29583a31fc71014207841708fe3dec7c0c44f07a93a2e1d6875917d2346c09180630e2639a438a86f91a1a39e4275802d1a423a2c04e801d02d208242b0825b83da08fc0448085027e0534047805502c613ec663823904b624aa745cbe9075a346c09180630e261ea4734870d1b6e13ac5558aaf1892115c23f84051d1634747c08fd588d2119c7e04f81875a346c5f4812300c61c4c3d484eb1892115c23f8405027a343473c8f811a3d3e5e2028d0d01b610e405d8f7d012a027c04d8d2301f6398c352813f099d3e063ac802d07aa0e8c2968fd5013e064a73ccd1f17d2048c1ca83d707da0fbc68e8d2308a210747c08f7d080a1de41d1875f0a56156c69043ad8eb200b45f483ad02260454624809d082636940c9c01d032602fa1d6ce331b8634345f48aab155e3f8c73c80011f2e34842098da50a4a1a741ea87ef17d21d6468f802d0e1a1ddc7ea809f080600740c68419041206440c983ad017a153402988229cf334347f18e791fc93f7e2328413025a02746f580bb01b63f7a7f2c06317d139e63ac8d1f1b8600b45f48aab155e1c5437c84131b4a14ac2928d210d3a0f542ac8fd5013e00740b48193017a08240298e789fc7347c5f483cf07da0fbc68e8d23083a3df43bc8f1b0e3a018c00280031f2e3f246908c491f623f860968fa1813a043a3accbe916e6007c7d08d1b0246018c38887050186343407284eb0e2639a40af813f0fb2024c1f4803901120944691825902ce0d5c5548aad1e0a012c68f802700520b443ac876f0b7a0e027efc13f029a057c26f8d1c9fbb3f6c0614e8f818600ac1ef841d1d1d3e4605f81491f213e867d08e329fb30f540878fa38ca63ad27d0cfd917d23e840898fa29f432dcc5f480e51f42347c0e3804b1fb71c0c78d8da69fb32fa45b9801f1a1a030c3818f1b1b4e044c08a8c4908ca02746f58413029202ec7c880be884b10942014fa1991a3f4c6868d1f1fb211940968fa09fb3370c1f48be916e6007c5558aaf189204542098da50a4a1a741ea80630e1a1c446db87051e0a00247e48d1d1faa3f5e04f842308053f562958d2115562abc75185b51a453f4e1d283be851f0a3c0c34fd18fce1992745cbe9024611cc624813d1d153f3e0c9801c9d1713640a18fc902be02547454fcd812a03ea7e5c2ad02a93f260a1845901f53f1e11f82511a463f162b181ec9f8700d401b82c69f83397c1d14e4387c2390a350c14b0d413efe04e8fbd9f3e37aa7ddc22303453ee601984eb15562abc1cf839d0a4e1014758847f1a3a113c1f283b508463ede7bd83d49f6b1f8c2674fb38a02219a7d8c2e91f5f158410481f11b76019a7d6c4cf098e3eae35285009f533c7406147e5825a1f927d3c03d058d105633f841509393e962b48dcc9f47045462484651f4302747c98dea9f3f1274087836d0f053e767ae85fe9f37348c0fd8201198e32347ccc52b1e993e5e0118f4919193e560e38dc89f270ef420980bb017e03247c8c2d901d93e3e28a8ec085df0bbc178870e9f1b08bc0394f8b8ad235a27c4c20d00c93e1e20e8f7c9f0b08347c1c1c31c593e0620e8eb11ee63df27bfc2d71c013df61f08533074d3dee2b6856b0bfd3de605c80bb0c3a38027bbc58b07aa195c22784829eeb195c23e4f738ef61e9a7b8c41d07513dbe31784dd13d93db6737878c9ed71c4438287469ed3))) (q (q (ReplayFast.packedGroup 6 0x3eea68fc7830221060e0b581829a3b1dec3c94d1b8ad209441f786d91ec21622663ce2700c531267678484898f0fb42634be98056018c38687110eee1c147af4b739eba3a8a557ce2700c92aae22b875e925b142c283801d07720edc1f287ce84bf03ac720419789f2126a03dc25f16e6065c03d81131e4d1f760cc80c08e3715a42d7425f807e065c03d811300de409c5f4803907d21c6c68d81191892027400e8d1d00f204fc76684fb0fba039468f8ff500961c0c3838dcf1cd205946638169032e01ec089807303ea2aac5578dc71a463e6c0f0825f12593e6e0c881730746105c2078ea31f35347604e8deb1faa042238dcbe900f6044c81383e9198e2aac5578e331b4a15fc38d4d0d880a11225f4c07b205e346c08c8c4909d63434072802b007e065c0898aab155e347c4638ff51d22012c20284170e021c1c3bb87891c861124691841d07de2fa468e502f807e0b4a813c19700f6044c812c08d00dd39ae0e3902480f701ec5b981971cd63c9e045806e9e1b07640e8818b1a43026c1634c8d80123c1238bcf0d01fd01ee73581970e2e34847c68c8d00e605ac037808d198e0704010807b07d21f7407281f500961c0c38387350f12060c79383a3080a347c7d1c55108991f760cb8aab155e13ac26f8d1b0fba347203dc1971cd601bc0468cc700e607d45558aaf1a1a00ac38b8d211f1a323403d802102d6070402287031d1e1cd46e78e671a3a3c9c6e383ed0fba0e8c6918d1b080a15a479b4717832e39ac38b806e80f7065c735806f089e409c624809d1bd6043c03d8fa2a05b3ad432983d4a04f065c5558aaf08ae116468d8d1d07da1f7274ccf67094d39ae8138e6b032e40b45b9808b1d3140b60cb8129189239ac68e8143026e346c26c8ff988ae03940af872b0e5a1c7438280fb00063fe2815c6570b1940a606d80bca04f39ac68e8d0d07be065c0948c49028604dc68d84d908ae3f9e20e8fe6a04b008428c8f951b82060a811c0211d1d3bce20e84a68fab0ef43ea4e6b955e2aac735819720120fb472a8151118a3abc045802d20463bcc69082570ad20f542348467202613041d18417015a17fc00e850f0b513bce55781971cd6402455583ed1caa05440458eaf20460b1c462802d0aea3bca811c02d035a06a480ec0a51e1d406e1ad874c9ecb0f847b2501784b640060a880829cd7065c5b981371a36039427590011a42406c80b8c8d1cd600840cb81371a3604a4624845700d608a43ec8cc7027e07040af872b0e5a1c7438280fb00120102735cb732002348480d9017191a00e4072819700e2023466381f7038239ac05981e110e939ae1d185151cd5405e0cb81371a3613ac07281291892115c29590170745406e8008d211a1a065c09b8d1b09d62dcc0948c4908ae2aac557901d011a01ac6639021191a00840b581f72035408629583a3082e103c80fcf7b0b1140760cb81371a3613ac0948c4908ae01c46f181f5191a00840b5901b81861c0c39a8e671e4e3a7c23f5001832e400438bc08d0e2d406628385fe9cd7008402581e10e0621d439a8e6b0149405e202847f0f4e1c1468f8ff5009540060cb81371a3613ac5b980e507da405c01c8085047e1f6409f819700e207d409b8d1b0252312422b856120021cac0af50018e3a373c80080faa02f15d41f685611a1a0e540cb81371a3613ac5b980e50252312422b9015080a11fc3d187ad0e323aac1f0804902be348c663813f0d2d40561df839ca02711a42338758a02306b40bb476b8ef61daa7e8c6ff1fa13a4604e8e4d1d2201ca807c5610ebd1f7671984131b4a117c09b8499093a15fc1ea84f90fb9403600180c2a01739541b88eaea0130fb40a98e54a00f0f9c75250058ac207f40f650038ac207b23eac3e900660edc3ea83b4a003003c0f64fff826201ba7fec2cf0c3d3fee16082569f470f540a58fa29ff300240214ff5832e071c0e48c8d198e19460468de086df19441b786ae9fe30db40874e99805a0ef41f48e989fbf0fb40a68e549f8f024479c4fb98f121df24a5c94b07011bf637e815e9f0711bc236875897d305342358dcd1d460fe47d64aad811a238e0a6846b0106021c1ea8017049a3e8c08847598a42149c2ff4697811a1faa0cbcbe90eb21a5c0cb812311d6346a0cbc1970d2e0fa43ac8179005a0ef41db88e31553027400e8903835e143c0bb48e38eb21a5c1f483bd17d2240c68d819700463f1c66380630e261ea41068179027a3ee411e88e292071d6434b88eb877a38ca34bcbe9032e05e43ac8697022604540918c491a3602743f948c5805a023c12d87e11fe11fce2098da5017602fc30d80eb1c011a5e3ac8be91fea3f1c6638697032e008c03187131cd200b4106809d003a05a47ef8d1b0e2a1be43868d0d072a05e41198dc71a461fcc690804912051fce68d84eb1a1a15a41ea8dcd08da347427d842b0f1710744c54697989234347fa8f831a36115c09e8be9032e008c7e38cc700c61c4c3d487150df21c34106839502f22aa4556823302d6371c69188c509d6128423f848111ca101c20485010d6e1a9447586410d2e1fcc3c5879b0cca15942ba80490e313fde28a8db49f072fa40cb8fc7198e08346d285151f06347a7fac3ef1a460fb468e83d71a1a0e545f481971fee346c2288ff49fef0fb468e83cf1a1a3fdc624812d1bd6) (ReplayFast.packedGroup 6 0x11fc1ed8d378f5242a2448d13917e644cc6978891074634dc08981191d22314269bc8911e62325489c8bf31a7a071c8998d2f00f6139c072804b0e061c1473387932122176489b8d3719a62ab46284891a2722fcc8998d2f00f6139c202913f1c6a1c2c89e80b3016e1404072880d00962294448806b03720e6444281a302f6325289fc113227b44e45f980730452334c03d913b8bb234f289cd1331a5e01ec2738ac51586007c89c840f082e10147bd83d5227601946d381f5023a3144237868b0eb2163289dcf1b1cde1e4471a83f3022604741ed8c511d9a34da89ccf31192a34f47aac1c71eaa43ee87d8710a26f44cc697845700f62b14561847f080a0fcc1ed83dd1a6e350c7c59135a0260e8a899cda51a7a2b1456185270a421a7403d8f8b0b7e350a764c3bd0739041e0838ec8a2630fe4215505788a23fba7a5c16b20ad16c6016808f20d50ce619c8f4a8b5716c41e885aa8e2f0bb42b18716a25f02740844e77807a39da7b8c3df1ee1169e2d185a707a93c867818f20a25b1c54032512b85420682148c7730eae080414851298c1a18d2893c34b224b0dac18050db8c1e24fa33bcddb1b6e07bc0f583cb0ced386622b90db1c32019a309ce2700cd0b6e30982db0c75448e16d86131c010d0e1a1849ca24319e411c511f8cf6162a88ec023040238aa88dc70500814466342858aa22f184449f511588ae0bb487188371df93bce2288ef2a227048c0335111827643fa887c13100e521ae4358437074d44360b58dc69f13008c7c446838d0617fa885c03900394426094806ea20f08ac038510588ae0bb4871800f1fa9440e0a5809d1fb144061bc81250e6143fe1158072a1fb0de40b34efd8ac63bf287dc7051db143e601080c2a1ef3c6c38e806300063f2287ac177003943ce1289068a1e3094404686989c9f0bb42b18e4ea1df036c0b350ed8226019a875c4e321d3107442f50e784a21a62835c25120d5439600c8937076d3e560108f949eb3141c29f4ee18f223c6c7ac4dc986aa1d321e4c02b1b923b8472143c7878e00441e490e305da1c8639086f903e1438e176811f01fd43860928e9c83370a840cd50df82563b3286ec09b01d202f286dc11d01f543666ec8066a1af14a429185fea1ab0fb404150d38a52148c34e43cd8ac2081c17683cd0eb61c7c37c80ff001e41ba77ac02b083a3bd41d450d188ae046407d50cf824a13642288764a19b04840344fd59b6e376c07e81eb027e3f52865c02b075543260e08044a18f1484293869d092d431600f81231fb9430e06a842ca18305ac80150bf890242f677d87aca10b421403450bb9c32018a85cc67b0b1d390622f84f91c8142de09190b5a10a019a7d3d01b03e100ee01d8fa6a167053408850b185da23e2857c01b017942b64c78445130d2abe1f981f5155d42ae73490a98f2a0fca853ce2900c50e3601c83e907690b7e16f838c903b03347314819857a0ab40764817903a205c21b8818a06740cc02150a5827e36ba851c271071d42861ec909f89e60fca84ec01b033d426e10b8068a13304e406040a98152007284bc42d1159425618e83230626266a4b3c9672126237418288e0a127259c184830f12d142461ed84db07e5423e21683ba92cf237c4b3831912dd422e8458bd692eb423c4bf896d060a25d2847d08f12de0c444b4508f86160c6c4b340c78196031c00e508d850e0a3405f449f8cfa127a7fec71f0f2936a6068801c93bf14ec1dd48a3819e007221dc8a313be229421d88a893bf10fc21e89e091472774451844713bd348629d8da893db07240e18b5a8fcf18147fe47638ec61f9a4f4c3d3079e279e31586290b5122b6456869b13cb279421e843913d127964f3844313d91a6e222869b087e27924f1c0c101760a1c69049498062017a4a3c9470aa6155c4f14947929215444a3508b883a2f72844c5d31905421e08e845701f542166ec847ea107176c641508188a20f6c3af507fa01e32f283ec37104ad41ee08a821500cd41e639086f903dd41de3ea8c9ca0eb04a4619507387da39523b4c7690f5941c61ef841d1fd141be2b081f0a0db00ac1d4506b87de0212834c3ef1d5d419e0d98540a0cb007471c81ad058d1926323864907a9418e17380eca0c300640d04efd848a07ba457c6ed0dd61834457436386c63bf234cc03907d20212320c6410d31417e2b4858a8c8b191417c4e7d88a239f282ec45f20b70fac1ea50598046086c0325057843614646da4f61872a3d826d9c6a51b65331e0918cc71f351f061ba86b48a731f0429c50558ab2195c2c54ff19fe237aa829c45f098d41461e985888fbf00d46f2461f8c3e1f7c1c0504f89f23b2a826c13700e5412e0898480a093105c7385047825237aa75bc13f1d6d411627990331e09410e81e90419c4e3e6a81fce6f1c6940f600f903b8246018a81cc705018540de1ec903589e6030c819cf5f07e540c6046875c9d970fac7654db19b9e3c6c2b082090ebe019422780051b62043a813c11d1dcb115c23f40f39b9e3c6c2b082090ebe019c03280f31dc93cee100816b1e75238e1f688e29feb0f4c2c34fd5847e021a7ddc56d0ad6104420585fe9f3713b41f9473b8e761f227b0ce430ab61daa7afc70b0f313be62768e3497d30f645f441858e6a00540c280951df138b61008e2c9c8319e424b4d238a56)) (q (ReplayFast.packedGroup 6 0xbb4879520b8a7a0eea904c117240f0bb48b648b5813a055216cc7cf017e02ec16c88b48f3708d482642418f360902902c1730a25140e176811711ed06f60de8502a14b0094852419788be065a901c2e90659480603c85aaa3ff13e424b51fd826e12728fdce8102c53e862d283ba8f7f04a47d04631a0721e4a281c5030c621efc3de51f982be47de04a9028a3eb17342dd8d7ea3e711445614f6788b23d9c25351f18b9a301a8f7c5c11b053fee15e8ffaa3db05a480151eb89c6424420e878f0f0a129a8f4c2870516067a8f3c3d907b633628f2c28d050e02f28f1c4ed19dd478600190d0a3bf04ec11a51dd9a0216fc683406d826a01b28edc2a101794766074809b0175475e075829921311bce20c80010751090e202811308fd07460ec81d1058d090612082430de5475617481f2a3a704ac08751d1883a129a8e7c0c9058d0366074809b01b146de0a191b6a39b04e424c51cb8ac2080c75c51c98b9616e468151c788ae0f328e2c5cb0b9e34128e1c5c7238317646cf51bf8b722f8a8dec5cb17bd46ee2ec8c209de300b40a880791de13a0609f8e80a3730a8484c4ef19de20b1a8dbc1171d3946d60a9918784aa1fa2749c12d1a4a027405f814902963a4a12ec3e9230d083e107856104b93c4e1f6814d1e2604428d9c7cf0039097637c87390306097475c51af88ae46ba39dc56103061cec2be4f9f82ce1cfc24243439c9a04a4232904d06863e7a8d8c2a1069146be08c847ea35b005c098869100ea01ba8d5c25502a636ba8d4d1390f46433a115c22b0335469e09891a588ca12728d1c12f046946860fc811705da3bf441b916c894f050c22c84a6879b045c1e6519f813a04ac05c410d826211940864e9988a2136474c507d8fb241f434c519d84be0b1a8cdc12102c5440e23291029fc311947f0519989de0dec0b15197805a38e288ac24d010e0d9c13c4f03805a4452625c0611e06312a3a0c7410279400601a9000a32b115c08e8480a32705346d79191802e04428c7c20516f946361e9858aa31700dc12d5189849a021a8c3c62b0c5a00e41dd5185822604846258ecd1a4d460e22b8451168936361ee83db1b19228e451808f0d32093412587d907d200b48a58f0f1c7203ac4629153230318ac1dd48a383b6023c34c824d04961f641f485b1005a38e48a983bb0c5624dc4514fc582d63f128bfc1231d6145f62c383d3092d45ee1f0906ca2f30fb412885691d1145de1ed917588b21c628b9cb8f172a3fbe22885631fdd45c60158e42a2df115c2288c5ea02f0fb4016808f202d45b622c814301f945ae1438289069d45a61468289021d459e041814904b5459628a8586a2c70fb40a6808304ce02228b0c1d900b1457e04e812b054202fa8aec46f1ea5456e0a68d24a2b30f4c2c651039a4a04b4881515787da02228aac3d10b19380630d8e00a2a718b406a82c6a2a319ec322514f84ee09e416e81e2914700b445187e0a29703a47875115811e0212727c11f1c9d0a461868290925b17bc4964f3b80463cea7f4c3df1fd13e4e7c98e32a12b07e488a4e19823a386277ac3df1de9424e84a9092a1c70f647cd4be9803e2fa2748ce9107453cf60fd8f3c955b0fb455650cd88ae438a1e3c013078d39b600f90cc8d37087473643f781b61a6a04cc28501310e5e1cb83f69a8714446a149df87ce277a690c3e71a41418e06690628d2f0fbc34b437387da0dca3e7c62d0f9d44fe1e8858aa2771a14113858aa25b0a840d150f38ac607c2839c12b225d40ae1408283040a07c2728c68518a1389e22884a69a87194c2b94d419c2a12aa69ec11d1a7909fe108827e9a7b0a141408efe8e7b1cf42d4451d8a0e1472697c4ed08fd34960968e509a330ef41cf432b8df244b213fc28104fe04841954cd388c61d62195c379065532561ec90ca98a31194099849c97e708c40384b7f826a01ba562c5690b592b0e26f841d07be129a29fc53f1a492246713911290d708cc785453f98a22fcc29f8d2f09da43cc3c88f1b10d644fc889486b98a22fcc0918ac515863c6c733911300c607d40118c951e6214ac2028417081e121442ecf7b205514fe6a0913b19a641cc6a183dd21e61e3c3bb8d4311222dfc04784131b4a23ac69e8ddd0a423464299853f10d62172879d13b19a641cc6a183dd213d41ce44885b116fd3146692889116fe31441ee8d4321e634f42ec8cd298a34544628875d1a5d314684f87910f323aac7339151229e452c628889116fe11cc08c845709da11fc20283bd074614046ee8865086e111442f815f101a033409f907308614546448808b16fd453e4488b7f011601ec27988590eba14028a6c3e507a9452e09488911e4e2dfa8a4c7370e85029e053801c891312241ea514787b613541f94e939cee3a4a8a2c45109013e7e09b809d08ca3e7c8235143811a41aa8a0c1291d9944f630886349d4b102c2438ea4912301ec4488d41a27a350289fc2091a8144f62e58d3c9e97071c7a55139872a11441ef8718a26f16b42d583750ae212ec17c48919122346489b913d0a5644e289ec07b227a34bc89b88911a320f6401583a309ce0fcc3c88f1b207a3c140728bf30042012c64a81b91e2b08bc78a8f8ca27b44dc4488d1908263cc489ccc951f2a34f289bc8911a3201ec1ec87050f26427a899c02b1ee122461f48890a153) (ReplayFast.packedGroup 6 0x74c46286a707c2218c2a288c50b7e3012353c8c507c2218c0e985450b7e231443181d318be04540e988c5194a008c4318c5f07c20e54945856303b61a9c6b541db82d623146d28f9d0a2a06e40ed81831ece1ccc03d8ddb2419151660c8d75197231bc2798023022a429a0e9c86303a60f842a285bf1772050c7be4545980e2ef4271841d028649dc2538bef0f621ecc38e877b1ee200248688c110826475c7b344a38046426a0e9c8630946218425088a3005a16c427d89a903a6079c2a2809b003a05dc2fc842b259515164d484a1114600b404785b10fc210c41268545010126a625088a3005a023c2d88f0f22964acc4d48545894213ec0aa92cb05761512430c863094614cc250808f114616c42098da51eb23e740ed8f671c02437421888609f3b00b4047914b136f4a4c4d4c081049609347f944a38942023c01683e1072a228c2d889a909c642443c8878f1e361ddc4db8f9d03b6074c7b384fb202e0af404d801d02ee17e42f9842b0d6a217c43484a31ec9405e250802d011e1f84218824d010204fc9634f67805a023c20981391ece476412d4f9d8942023c01688a31e1e452c07592b304b63d9c27d90e89ecf104c80b49b7a11e4ae4033800102423e724d4c3e1072a31842b18f6690c7023c01688a30b62027492e801d126e01fc787914b01d6096c8328081027e4acc962886309f626a460285bf183126a696583e1072a4a646084863805a023c04e801d00fe3c3c075914b20ca020412d85b1126e49741f092cd258a4b4c29984fb135213cc43149a9827e036c9458ca51ad6008c09184eb00d2243438980b10256040c73489a900f626dc1828160a5a735d465c92d180464b3e10092b8a59b023c01685b1013a007449b925d114601fc787914b01d64acc12d9065010204fc96284fb258e4b2e29989eaa593138c43149eb89be27aa963c4fb21d60f841ca92991ad94b1620990171f7d01fe0e981db005a023c04e86a122ce02041e7807f049a00746f58177025617cc75a4f6789be3d9a838c4e320e127ae20e89ea90c310744304f63926e05dc7b183baa58714242b985e50a5d4ab603d92ad18c14b063ea8bf4a57f1f5464b52bd98c63df622c8f7ca5771f546a452b9a4d2019295ac5630e2a1c3437c877725694ade6ed878503da1674255432b8ac60cac75c4f7d883a2b0c7768f7ca56b07b40058e42a567033421852b1847e3f12957c16b21e549a678d9268a55b137c93b4feb811e3faa036c22500d94aae1018182a55316d457952a78b7e2c62832c24d20c94a4e9498154a54b16d46035277883a050c2538459022e1ec43d9871d0ef649dc07d5253840e494a800c3ed20014a8e2df8d98a54316fc61049ef944e2894163495592aa155c4f7529f8b7e2f3294ec1ff17cd4a6e2f78176a533158c20e8e989ecf10747b3529785c222b294ac11717dd4a4e016808f049a02041b3827aa523137c838526582464992947c4910179423e1008205192138ee2fe8e3b211d3fce8a58ff2a51b0ff4216427d822a048c62e4111844e09f203fc3cf00fe0442945c20119494616091918484f3089c13c528981920552943c20114f5126e342849aa50b12d4216468380d236ec7e246718ce21a0a941c31b11d14a060918115168529de0918a7681f303e407e800f079607c293fc1150242313a196c37b065949f60ea81cf058d49ee09081231a5549e61ec83f2a4ef00247b841b1a0ca06c41635275840a01ea7cecf711a6119b620a849d0cda3e72939c3c3078a3b9a938d1d9017e0a34163526f844e163c340901ea4db197473e50b9844e42e2935c3d3093949a63c8909ea4cf04547845265822a31aa930d2611a750cd619a80bea4c7080465952618b8614fa917c6850b19257e4af86c51275405e09c922e918b405c1f682b1055a231292fc12b1bd509f61c3827ca4bb0fb40a68082a4b704840918b74a3d3071c0c14e9582d2066a00cd1e9003200d474a52599bca09ea92bc039039e14f40db410f8226043a92ac7770e19494e176906f001e03e2928c38704e909e61c38278a49f11c41ea45b78b9e16dc2e48d7e94cb299453382c6a49b087c13a524b8b6a16dc6c04a1b943a286c163403b807610a41dd52498c5216aa923c01b017d49161438289068d490e2288b76a25b087c89652418412392291fd15d022136e63c187e30dd51a9e22b8db8849f093c35385aaa47b1a747ce523b85da046c33b8f32a47300e41da51f9a44e050c8fc449b88ca04cc24d519f8542467a7dfc12d08ca3efa8d2c12d23492b4612e8ad0a46f123c1a5523582724762919c4df23a148be1e783ed12fa48bc24e4901886a24026dec1151b79451626c9144a4630bb433b519388d6464a917c67d09fd127e09c849e916b026c45a517587be45d2916c6a10fd142ee08a90bb244d48ae0b9801ca45306cc2a25227822a3f22912c3db1b39488e34c81b320f9488609f87d8a43f10643bd917aa43b0a6c060521b8b8e2daa90cc5cb19f1485e68e8f70a42b172c6785213848a158c0b58e86a4231e448a352078cc6047c2404f9f8f9e0eea792cf2505b13ace3318f9e90b70fe46d580b88f03045c9038eb3236d1da626c90cf024a1e02115c2a1026a030405f80db0036012c0dc822a86d30da4359432f8ed20cba173c0ed05ce216a882c11f2209483e32982fea41b)))) (q (q (q (ReplayFast.packedGroup 6 0x10c6af804307c20e9403f83c9118e14ac0e6929f0042228c3188c108793010c1f081cd07921e3c3bb91710b7230821e4cf9b0b72304a13cc09f017d010e01583e1072a01fc2b180431e060f2400f8279044e182431186fb0402228c6b6806502461c543868f3b0df21c6404a92af089e115c17491d318c11bee65387bd1945188e09c868522d6147a304ca7511462bca29bc7771d063f1213cc01f00f649d413c43c9808601fc7818bc700420f2228fc1390d0a38cc2098da50afe114e1e7849c848f105c80f4043808601fc12382eb08a635bc81e8d7d0e1a1ddc8b84453803e3ea440a42eb874a0b4a123c3a500fe30241698c03180e1bec2288457180a437c5dc404380f6010c00f820504f1010e0218c09178e01ec10383e1072a091c60181250cc603a48e38c0517720fb40a6846b0fb62b7c3f18743243e133a123c02100f6104c7df8bb905da4abc81c8742808701ec12c8179039a010c0bc807b07c20e5451c8a3d1812300c10391c70cc604945dc80e9180a0fb40a6846b0fb60ba43f184cb099e134420c82470ef245ea123c563072a399c3e28dcf1eca12142be906f08a6115430485b502de147a0e6c3a500fe0b4a021c56300560f8400f82051cda1c5438687110df21ddc382902b22e2432c02186230a6e03740e6824705d607ba318c6311f353df679c8cb29ecf05340444f6180fe3c0a3ded17124aa40f237fc6f92005131e235814d098d147e37f87bd0a3d3cce2dc85bf17513c0e1d28f009dc3195c2424d5f803e40d2669c6490bfd32ee2308cd2986f19e42c74b2788be47fa134c08904d2020a13ccfa91cd9044633d838704f20444377824b05ca078a53ec3ed255e3f1417482ed047e2d040a68a7c95bf05ac8e5906f047e0ba453ed1910111299e0ff876a93d7115c176878d0e924aba4dbc7411d9926a61f083950ac6080403487150e1a1be438c92af089e115c17487e116810f261e48c06920f023479c48c5829a1f6a451c021079121861008fc49003471c61847e1813a474a3d9c16b0ab638c439c86f90afa061c18892ae8ed70bb495746fb80560f847b043c9838e0f22341c39508a216c63b59132865b196c196408f8042023a195c6630909075e284857281d33fbc3d19144811f030c10d8f5080ff03a437d85b100fe2c0c0478de1149e097456f83d9072a075c48384f306560fcc593879104123c6c07980670d06299a37dc07f120e075c074832b0df64a9c57d46fb81d216e495440e9811e01fc0168e3901d11a0e089810f813a36c2074c1d7120e2314074810f136d0cae79882230a5602d40d1410f80fe241c07580e9005a38e47f5407f80fe043c2d88683149e2c0c12e8adf07b24b4453e410f8d0601fc087832b0b7e2922341c08f005a01fc2f785e305861a0a195c10f00fe1ecc08786fb0b7e008c03f8b1507da3c0c943823f06551bee087807f0df61ece2df8a7a8df7074c087c08f005a01fc2f785e30586043c51f86839f8e01bc2978177074602b400e410f80fe29d4016808f00461a0c57583ed24ba3c0c0878a5c8d0701fc12e8acd09420f841ca808f005a01fc2f782c3057e29d40118177003a158c0b58201012a22d404e86fb08b22972087c23f022a0804341407f805a38e4087808f0b6201fc3f087b30faa358c5ff8fc70b96359a3f0c7e100fe043c04785b10faa32840e988c51abd1f8603f810f0f67023c2d887d51a9901fe087808f0b622314400886100fe366c2e587e080ff16c4047810f118a200443083a507e201fc8f585b118ea172c3d9407f8b62023c087802d118a200443083a5013a007449b807f1e1e03ac9599167258a13ec8848c23083a138c4f5854d12a521861d283f1181635e4036806f09be01ec094927718c92006462810f0b6220044308cbb10c7008c77090a090c3200408785b110c2218c8388c3690c720042d883a5118a0fc426d911c90c32004047802d074a231403f8f0f01d64acc8b392c509f643aa400c8c5021e16c46bc880125223192400c5b1021e32ac01188c51af200b4047809d00fe0804787914b01d6459c83292c5010235c409f812308a22b0c3dcc0691cde1ee23f0cc1d1f8e36723d9cbc11f8e31da399c5150305096e78d81db8f2242420e9c0231dc24242087c02d1c72023c451810f1f8e074c12d81da8d4f115c1e383cc84b716e42df8d6083b7352c2da92ba83a7043c7e3808f0eba2314016806f00e22dfc09481d3010204fc0ed825b0b724a8a2c9ce4f0f1d096e0478b7f07c23f1c279825b0b7216fc93b8d3884b7023c03781291f8e16e42df8c7283b70f841ca807b03b635dc62f91c71ad5076e1f092ad0b6a4af202dc06f00b602cc1ce41d3811e092c12682651fe5043e0e988c51146043c6ad85bf1a8d043e0e988a3011e043c5fd85bf2581043e0e9810f04b6076a2a2c11b0945096e04788a304b616fc62b425b89c6096c01185bf20ed076e0e9810f07c6228c6298143011e074c95f80231146314c08a85630402076c6a28e4b1e65096e22c8143022a0f8c85d806300221c343c291770b2612aa087c8c5114600b404785b1013a00740b4893700fe3c3c8a580db01d6096c83283cf258a020427d813f0a8a0f8c27992c9213e20f43cc859d1d5621a40af8f2b021d15161f192bf1a8a008c26f85630402048c22880690e1a3fbc95b880083a7) (ReplayFast.packedGroup 6 0xf6c82185f10fb603dc51a8395201d1f6e07b87c3946a292c0218c95149a1ef629887a184a20fbc562477185123f82247c795212110ce7148da682cb0a440b280f71481059603f8a1509c60f6c1448287051a007c1f987910f323c6c755806300ca044c09081f5225e2ac409f924506ee059406d80b8852f04c43ed42919c7200e4541848f05220a5c50284fb0bfa0ae42198a83152a0ad41448fe114a605540a1841d123a013c4104297891e2a5414884d105120a5c5478fe114a6050c22c8ef48d3704dc8464297807e123c54a83db052e0a1c8a390430f2228b4733871d112229fc09291451d620c44202916d1c9a294a247c297052213442478a8f232e28142f88a8307b2410c7cd8a2d0f221e647338eab1122450453f8a53024a115c23f8481080a0c6c87791e48be300e471c4493806638e2248c46b1e25123e14882b505560a1c14684f907222a843b8848f01b64a3c05c448f852e0a4426882891fc2294c2498a7f06f6045c24785f1026e124451681670e563c6c34d854515363cc453445f191fe0c4447b4493856e0ad415585f105120a1c09c923724e1123e15b82b5055617c41438493091e49c23b8c2ab052213e42f5863915420ad41c882970572281407680e50f4229fc3b888090da2203a3d0c289050e0dec446889511420c3c24988708ee32244049460782661f6a301c2ab057203b214bd19705221344155828b05720a1c1468a0501da039400e888f004a00e454183d907e61e4c3828f050096479401081b90732067c534404f809e38e2148c7bd0c060a4427982b505560e4435b838b060628b41448287108a21043b888670c86181c3e1833d10721e842ba86650fda1d5c10082968f87206c0918115151e1f6c52947a19536082441c47718cfa0d04547812310350a463018a2d0f7a0a2414387c314fe1f9444c8a8f09da048c422884110360b2c3b88867068a20e447982910f4123ce2ea8a968ee30a1c42082cb051221143b886cd0f411dc6303877091331ef43e18a7f05120a1c27988990cae04e41a5489990ce19f43428aa10b9e2a6a3f2c4f3109d1f0e30187bd05120a1c18187c3108620fc427830d062213dc276883310aa2a848908a8e8f871ef42798289050e211418288408c071ef414487c314fe1d7454784ed00de04a43018a528f872dfc3dec7c30f7a1f94448c2ab05720a1c1468135111703b405c4801846201ca3f2c287051a04d405c804d1c711f6e23291688f8713cc53f82b505560e2c14482870fb6268c4d8830f061a23f43e189788fb70a2c1448287051a1f6c4ce8319062e23e44b9806b012600b400e47db850e0c14184830712d623cc3e1c06b0f7b465c04947b3940a171c511477fa03e19fc2c7477b8a4614a47b440978b72025a3bcc11518a91bde01c83e90ded1dae0728717838e012a37ed24316e91bde91c90e52365025e02180970ded1bee28a8ec1092d1bde2da8d488cc339a476a4097812e198237ac4eb04f9198603f85b51721025e04b92a48c131bf4025457b80720fa412e81cf03aa15ea195c4131b4a04e422f8fd707aa1274284867085ef027417b91d284fb04941954097803e025c304866104f915ee46d82688a6b04fc769427d803e09f403187130f5239a438a86f900720fa42ad85b51ada14d463080e5232a057c331857b027e01ec3ec87e904d208fc1338eb920063a546534661807202740a68ecd0fb6007408982e902d23eba318c2670fd1182600f8097003e205400f855b0b6a1c44382870d1ada35d482b800d1e09025e01c8e3907d2097403f84131b4a025c304845f07aa14247eb924b08be13e424b867519a518262ad85b518c235d408a845921760f8c03180111ed9178610f91b08a6f0034840453589d635b2242c50d0a8111760af8e270f0a1ca222dc13f1da911566ec84848793104c04bc09d1a4a04b47c887e480870f841ca807f0086025c046875d00da3ce403780712212044c0fa84550b720f2222acb8d00f62e4c8e38b408793023479c807f0ac61d745ce806d16f603dc5a4845705da1e3438b8749001e43ca07bc08d2211025e02183e1074a01fc07b80970b720bac2df8b9b1752048c7cd8791118e3c6c295806300462d621b0c8911f35079e22781c587da0f520c3c139093903de02183a500fe2cb45c881cd171a048c2da8b931ec22d4c463820100fe2cb40118b8d01ee26a403d40f780fe2cb45c6802300d21c5437c870d072a283c509859122e6404c53e40c58b7e2e6a04cc023198d025e03f85bf1665011e0f38f59126e0672021c043011a3ce4036875d1bc201c488481f5008e16e41f0909f0f221e3c3c98dcf0e0a025c87c8c931c9e30d204bcf7d1a561dac635404780f601c40fa91090eba0f841ca83c9008e318c6b7856313d5011e03d807103ea01bc0899109008e198c010802b07c20e540b591c714ae296c2758097090a12042028407081211541d185150f661dfc37b917b0756031404c85350bc1025e1f087ab0f461be429b40478ab6008403d807103ea44243ae802b07c20e5462e8ae115ca0f3422d845d08b20bb40b580e5089e35ac95783ed0e861d146ed83d50e0a1cdc3bd86f50f86483c02383ab012e03dc0dd81c50a6a182428a857d0b2e061c2ca866106360d84387460980de0e8c6f380b7113205f444543c999522004651404387c2)) (q (ReplayFast.packedGroup 6 0x29e43ec84b1097e0c044ef88450bfe0bb464889a984621a0482f4973997e0f74653496f87b6329a4b3c3d9194d247608e8da691ff04748ca87ad1cde1f94033801f16b201fc0fd8c8291ef147c658482f91b201ac41748f3803e01a2478c12f21fd22860169156913306bc2878542912b019c38a87131c621ea4448ce650af90cd609c809d066a3f82336c0bb23b23a2c336488f83ee484a446c96721262234477830711e1223618b830d11ed032e065888d13a21b144f9488d8d861b4c4ec40cb8da21b3c35e89d481930324065808290ab15ac28948518eb2346241fc53f0baa498225bc08506e2020a257c4b7095e0f52407c52b03391f9608e80628e9307ec88947238e461d2477347b38e3a373c939875e81e73c6c40a800701e51db601c83e9076d181e1f58e88861f15a482e41dd83be01620d0c2b7055606840ee822303c90ad61ec8f2e83bb0a2c143852b033d05960fd820114d1013671c804d0fca465c50f888f0072180c56d404f846e208a026c1650bb617645918165061e013c026825903ba181c3b68569056a0ae41f7860b0b5e1a940aa476d82ca17642e38b1c83bb05942ec85c7163a05942ec830f0ad207741eb83db0b5e1a9458941dd83ba3c6c3c88f9b0ed9182e1f7860b1b5d1db62b481dd1e361e4418783f309c60fbc7448b0883bb223c027888d03ba0592305ce5d010d077612c80671f12044c53b822d03b90c3e0b285d9061e2c2c02782b702ca096415a82570ad2176c2ec8b230cf60fbc446804d2232161c1168515148a29e41ea8f8902d6417423287131b6a2c4c52f8e6904c2138c6de430f82ca1764446804d061e3e6c3c88f1b22262912187c1650bb20f642f88ad6837b101c3b6404f82ca096415a82ab0716203c02785f102ca0de4446804d04b20a2451a812100ce3c6c3c891970126210c84882ed15a6124452a404fa32e05944078379009a0964027823302f20ad4155838b05120a1c0498855107e210c2c2858310a2182c18782ed02ca171c2ed865707b201340de8a2514a229346e68679148629048a28ecf1f3506f644680670e1a1c4478d87770e0a1e440b285d90b8e15d412c90910f661d1c0de8c948f6727fc3d98dcd1431203e8cb8a09101e17c4552480f809a180c518404f82ca203c0b2804d111a096415a82ab07160de44198093009e25da446c88d111f01340b285d9148922360fd8164911719ec2c34871845a06822fbc2ab05720a1c146888a869f0a24146810900ea38e20eec2b505560a241438347069e19ec1c8404d83ba38e42fb8287051a04d45bf804d017117de44881dc852f04d403941dd82ca077414b85d315750a5e0ee816504b20ad4155838b0bee17ac1bc829710e2215214bd19702ca077412c82b505560e2c71c82b9050e0a3403a829704262234035888a911b17dc2f58289050e25d4438c7710d1d0a5e1bc85f70bd60a2414381f910e201ac4ba896f0d1e0bb414b8a6090e30a2414681090a06298242ac289050e20fc421831110a907760b28259056a0aac1c581dd101f176455b41dd901e05941bc81dd0bb229e20eec16503f2203c12c82b7056a0aac15c919703ba21c40e181c1143521c61448287125237ec0358828904337040c1480f845e06823f2c5d302c91dc6209869a879b08948264091879a02443ae43cd85560ae4143828d026e222a0d0c28b050e14ac0d0429187e63474899416585220a2c1468165079a442c03f82890ee228644fd8a0b118a0f644ff811505560ae427980ed07e647943c884050826399c7728a148ee301fc15b82b505560ae41448287051a1dc41ec8603148623144f780ed23ca02e427984050826044c52087c39f36115c76847719c7200941448a3515a6007c462926714a9180e1ec8d5e886713cc21943cd852202340b283cd1e72094434c807f00e20894884860313fe282c50f8a09072a0f643ae91c71429180e30180e5077e202a1e6c08d05160a2414683cd09222c5c021910b15a50f36145828d221602341e680431e7216e456d43cd95ba0f640468f39056a0aac15b82b914ca1d740368b0f08ae0f320b2c291056a0ae4250816502aa1f0c3b8808d0d2e1f643ae8b0f00862b3a3b8c2b5057212840aa83db00fe0a2c14687e5101e27ec410910b0ee1208608a84590286138c1ed807f04a20fbc3f48a0b072a20842d7869309561ec478d871d0ebe019c0f4916c90430e542ac856922ea287c38687ee901f11640a184e31012203c77a8a34901f128415c83e900721fa41288e3a9013007c85d811500123c223f2c07f13fe289400f82b7056a0aac15c87e514ca09443f4903514a91f96145828d0086442c52a47c3856a0ae4250815507b601fc22887e50f8617c440447ed87b6410a3e1c3db056a0ae4250815508a21f9403f8395101e050c3e189fb0fda1ec456147ed9e36399c07987ed143d1f0e1ca83a508a20f6c8a390430f221e3c3af87770ac21f0a407ca25208627fa404c3db1416410c51a47e5811a1a5c3ec8f3900da0f3452a8adb154a1f6e10386a6879b0adc15a82ab05720e540218b2515820f34532477180fe288c0218a0a82cb0a443b88165228e1e447338f1b07b601fc3ed87e5143e1fb448389fa8fdb444c8bf8201080a3cc450147e59e36114403f900f000e03dc40a89fa8fb70a443b88165228e1e3c3bb879108a2) (ReplayFast.packedGroup 6 0x17465c8291196211443c883c120fd1fe668c83bd006624b44b342918522002400087f91866017465c884721762f32423ce330eba211c47bc08b077d211e09b884691c7485c1f9429180ba32e43fc8c3308b2050c4718c9d11d62d644048291026e2f32471cf711dda2b0a148c7f91866017465c803f10120a445e6884787d201bc0468c8314f629e47198da50afe25ba40fc09d1f251fee04e812d08261fcc19ac33518a11fe63fc8cbd0ba6320c3fd807f16b11fee3fc8cbd0b9e33042dc8cbf007e0a441f38465013a04b47f88fd90cfa1fea3fcc4650ff20a447c58cbf0b86330433c87fb88264692148cb5900ba32e426d83c1052232723fcc46500fe320c2e38cbf0fcb15a41f783d48b2f14541d14535874601cc2c2849c86c30e8c2c384051ee901761e0805d0b2e320c046807f194e2f345ac801f208a165c6418361197a01740468097197e094403f8b59194e2f341f680250056022464e814d186604542798da71c1214d2336c39f073a1864284852e8b2f0d844b943d18ada0f440198ec910a20fe41da4361994e0d8478d8791108d14761bc815c897311ac8a643618b2e32c425c8361179a007c5ac807f0e92320a1b0c36100e6165c28e8cb086c3165c65881f522260d845e645978972017453d8a7908be165c0fa87e5179a007c5ac84131c66369447580530a4243b433647e584520c3c6538c830b8e32fa2cbc45f0972017453d8a79209a2f3400f8b59082638cc6d288eb00a6148433681130272019c03f8e0e8973165c65884b9179a04dc3fc86790fc91fe60cb87e5a09a33046538229210512e62cb8cb108be29ec53c80630226048408a8c9118661054342925f0936469425c840d1f6d165e2cb903b1799165e2cb8361846208a464883611905165e039851d826a324402e8361011a320a1b0c361194e13b402e837901162d6439883c121550d860928361046232421b0c11300e504467dd83d480bb329c3fd8bcd00ba2d6400f8361197e29ec53c85b9197a04443c88f1b1b4e0194089908f0f3e30cc3f288f682230d8465f87fb179a01745ac801f0b7232f41e085c707e6170c64184d11982044464888e3211e30cc032923b0e1a08fc2cb87770d32432c64e405d80ba329c1de8c9d06c232fc02185c71905017602e8e33196101761b0839f00ba327465387f9197e0f0427383f30f223d9422b8c33005a497202ec3e500660edc28e805c8ff72dfc3ae8cb100de04a4619807103ea044c1b08cbf0ff600e464e839508ae32441e0856305da204e391878c8ff70fb403881f500de04a461981130eba32c46488361197e4354042813f047e158c17690791ce50d861b081130ff601bc5e647fb86c2045461981130f3d0d864098bcd06c2320c3fd8f3919791fee4098bcd06c2320c1f585750eba32c440f87fa91ff19246f7481f80e2089432489fa8ff70f0403882251922198c3fd881f238e41d2409c813197a08240338f1b0f2223fa4d4c14d099523fe65388478782427a409c5691026161c1f589a890270d8464186571026089c64889ef0cfe19cc3068cb1198228146198df905da23fc3678846940b0d844718c8293df15a44f78dcd186527be40983611906089c64889ef0ad20fac176830f0c921a2c35280670b5e1c3411f86769027195c4f7856907d629ec53c8f0b102618541ea8dcd061e19244248c3319621a2c66088ff06821b4c41949ef8ad207d482f8657140a33048478685196237344f78c32940b19ec8474a038e261ea479b49a993520f524fdcdf31bde0e8a4f7c4e911fd2126233846907a60fac352905f0b1216a4339901886c32124658836107d60f0465384ed1f361e443c787991e36399c38e87771d5627bc1de8c9d005a49740418c33027e1d2408c90d1179a00241d48e551fbe04fc61989011dc927be1e08ca71f361e6475587911e3613b45ac83bf207a03945e6806f022627ae910815e86c30d846588849861e25ca3d9c39d09df3b0c82e4361994e25bc1b08ca709de176c66044ef8ad20fac352867b0b5e16a42c381b31c060e343ec84bf1ad10d862778bcd194e09641e08e0f06c113be65384ed08e609644b984ef19220de43d9885910921a942b483eb0b5216bc0d986e30b0e27ac70147b38a020e3c42744ef89de1ecc660497392de329a3d9c2310cf6417a277c6b70a0221621e0c3c109dd14d612885350fd10f0665383dd197e1ecc01c83c1197a13cc4b98c8300fe41ac1288b59011a1fa40728bcd027e0534104801f1866019408a8e0a92e7329c1e0896f8ba632f24b3cd191d423b221e0c3c10f67259c64e43c1878213be4b78cb887830f04658830f12e50f064b987b307822f341eb85691f1637344f78c330fd208fc1288c8303f61d2438a86f91cc232444d485870cae19ec47f84ef198126a653d8a7920251ece1e08bcd00721f6492e8c33022a329c1ee8cbf1f160c3c83584b1098232c464184ed03f623fc40d88390bb6195c09e833d0dd633021e0cca700720f5c1e283c3078229ec53c83dd197e15a47c5830f1b9a11a42338cb1186613b408c89eb011a022c6418b5913f612b44ef85ff135232440fc82ed06f21ecc395873093f700e44f787e904a627ec25e8fa093f72d6426485a9075e14ec0bb80e5120a029445249ef80f213042d749eb8ad237346198f8b08ce11a48da803914f6))) (q (q (ReplayFast.packedGroup 6 0x199467084a121221e3c3c987990f0a1c1475584a70832104c6d288eb1bba2dbc27f8d0507ee202476a804b17ca045c0e3853f045632224cdc66519c225fe096809d1f2634924b6c819251125a61e7857e8ccb19943c888fba12233b247ac23100d6448c06046658cca2f941ef88f5011633b450d8b6e91eb19945f2871d00de04d4094853f2412311a332c66519d923be00f8e8e8ec7342c2df8d048ccb136c20e83df072a128427f8fe907e6311c3c8878f013a3c6c3bb83a9000240ec0318cf70226048429f849b1b623422321c4ed207d0ca63468866864f00ac4fd43239d464172190c2551b5d0c76739883703d50c6618c831d06520c8c4d2431d863225fc193896886330c74190831912d90bce32186650ec60bca3f3c5a51bbd0b5e14382d7058d0c5636289f486270c4c1868325064623ea189c31311de0ca44cf4313862a0c4c47a4755864a0c544cd46058c0a1d543f34a4d9bfe37f2525c307063e0c5c4cf4a45855e0b040764a43999a29062df8cd0947b03943044a3981261a6251ac0211b9528c61de803300bd1b063608a2d8382280e0e4805c8d832de40e18b4e8d73081450141cf8d821ae20dbc1cf036d28962e991f4943f174c8e14a198ba647224f2c5d323890fde1fb89e490ab04a474847f3872a3d923eac1f722191c3e29188548d23119c7eb40d9a32e1f52017c02f01b103460688e8a8a0b013457b42ef85020bba20dc64d07a90d760e0801f1f1236d4388800b223503fe27590b4806301ec0188b7b01fe2862018c50517e200c401c841b1a7e450c1ae441b8a0a2fc420d83dd0b8e3e6c66790311a55141620d80e509e600c484883f3056a0f7469f8d390bb2333c12887e9027e053493f841f9c16369a20dc03f0f223c6c2828d2b08362fc46d383c924fd106e07287930e0a012c20d8ccf0ca203943c98705083e012a282c7911e3603943c987050096106c667903d17e2194420fcc93038e34e220dc1c91a710d7666780ff8bb234e2018cd1507b213cc1f980ff1a5600c45f8835d080a3ab480a435d88360d745bd441b8f261e1c382878f0eee13cc68a80e5192a1134025854f1a710d7607f8d2b00623ab45f840ff9a2a0f6427383f30f323aac3c987050f1e1e143bb87910e3a399c0188bf1072a2af455c869116f600ac0728f05192a41b4899804b0006107c20d82b5034e45046278457023203fc07d847f0ebe1204398835d0c86102428282d10e1d1a467338395011600b403781130d22313c22b847f0ebe15648e882b521aa0fb409f83d5120212fc258885e8d23022c88440319a2a0f6401886911abe2dea348c3d909e60fcc3c88f1b145a019a1d6c06300ce115c001875f03d203fa018cabf157628945bd8113143e49fc93d87f30d2236942098fe1075a02fc1b680311f9d28b603f8a02944b180c68a4a1f813a49fa50dc02b11c7136c4714a1980fe333a504c4051c69280e10481fb199d1f0e3e1801f1f3201fc5a747c3940615a400f8c7916be3d047988dcd00f633142028c3909ce0f6408e87c2940715a400f8a09169e3cc429584051b9a2cf408e845703f6280c0334a09941215a46e68c91189a3d04798811d08ae01ec689840509ce0f6450acd3708fd28162028ed0856b0ad403f8a0494170084864477b845e413215ac2b50ef62fb40468a048ef72ddc00f8a150ef640ec693477b942a287c50d8d3507de282c699856916ee007c0328ab515660f54230877b1431286e50d807a943f282c699807b16ee007c50a806503ea287c69a85c3186e14fa50fcb77003e01940fa8a0b1e1634ca50aca15143e323c5058d3316ee01ec69881c90b7e332c7cc8d34942b1c443828a1490ab05cc29d8854943f1c443828b77142a071c6984a159db22dda502ca051995282e505807a856b28146658a15056a01ec0fa8d31143e288e83580391a35287e2df8d349433080464742b5942a28145bb8a1917da332c03d801f056a34d450dc5bf1a610ad603d80650e1a1ddc2b4906b04a20fbc0128039056a344250cca0519963ce450ac07b1a66282e2e58d308fbf41ac36c87de9413176403d4a0580f6176469849fb87b240ca4fcc5f90a5d0dfe1bf853e93df377489e83a292e71a4c252496f896e095a35fc6d10d7d259e35e86c50d76275a35fc6cd13f11ae635c86bf13a50d0e209834280bb0174653484788ca04b424c43c18b4206cc24242919cde40ea02ec847179a0f0464e897312de32f402e8cb9052232c48a3896700e60894844497392de32f402e8cb9052232c48a387911cce114426d8c910cc6120423e8113024e047c2028bcd1d2230ca4b7c05d19720a4465891470f323aac3c88e6709b6211c5e683c1193a259c039823104523244641896f052232c402e8cb91d92166e20281251d610f0602e8cb9052232c48a3878f0f0a1ddc22884db078210748998e27094a0e9c5ac813f22723d142cd8cbe908f211c02e8cb9052232c48a387911e3640ea423c05d19720a4465891470f1e1ddc3c88e6714f629e40008f71193a211c4b98bcd003e2d6468c8ec90a4e1484202840f0bfe3ac408e81271866324417bc46f05ed25ce3cc8eab052232c402e8cb909b6259c0378073046208a46488c83011625be5ac80e5024a43f24b3c7991d561e4473382911962017465c81131d621014764812916b23b5c6194847800e) (ReplayFast.packedGroup 6 0x46470249158586462a46acb2917be071c5e1455597b607dc5e445498aaa234c2a488d48aab153c2aa8914810300b40404ad38dc60e3a4b1c96300612b3e0b985fe957f2d0c597811b16e925360068127023e2eca23dc94d08f6257255dc20524752a061b3815494ff00f41f3920a92c749fc4b148c3918601ea4fbc9f7252a2ef24fbc115024231324b2c0531b59258e08b8bbe92c325844b2896313ed29f62dc8d929487087433188948f87007c71542919f9e3802006c00d15763322006c00d00f5090e2b883d481b30a443d6400d89da00343e1806f0226090c8848c39148603640168cc507b229ec7cd82b50f221e3c3cc90d51cce1c743bb8eab027e240623f90d112023f92521c00d0f8601bc0898ccd09da2a0453f8b5f01ca29f41df87d907d204fc0af8e690f2a42445214a7d94fa202a3e1cbd5024633345408a7f0f862d7c5f48cc520860fa45674a43957e290a3e1c00d01b233141ec8f9b0f221e3c78d87772076444c00080231c863dc466882b50f861ae242ec0231c55003655d8cc900f613b45698cc507b20fcc006807b15a633141ec8abb1992022c5ea8123150229fc3c88f1b2076444c01181f518f21ae4798852b080a105c207885d03112b4e00683bd15ae0ad41c6842315a52b5e03d909115763324228800d00f60f6c0458bd502461e443c78f1b1cce40ec8899145000e008c38c8c790aee3d040184ad3801a0ef403d808b150229fc66685bf0b96175466880310a7e15a479f88510cce08cc2c5400d801a024a520c4571e2e465232cc6591cf900365af807b01ca0034662903707b22902006c07b01ca2a0453f83e9199a00345678a4195763324121802118f2001c03d8f9b0f221e4c382804b0372403c0188f310a563c52121c45108ae0ad48a08c38801b2aec664807b01ca2b4c7cd90450f260034382804b038e31e41218a40958b05343f442439576332403d8f9b0f22399c2768ac51ad2113c80780311e62090c7c64ac5957633247cd878f0f220fa401c855907a615c438c9081158a115c15a842318720eec0a685a10fd12b4e1f4807b150229fc567c3dd07b6334455fcabf05692b165408a7f200e2b0620b8fc0957f172c2ea80310a7e23ec2b486a508ce11a480985a90746161c29d8e8495772aec521807a957701ec6668abb157b172c0184abb950229fc55cc7e508c611843ac8da4956f0fac24c468987ca126622f81371b4a104c29a849923fa13e43248688956b08247154ab3916a3e4a558c3ef22052a9631a8ddd0c1a161a551d03d02463afa550c08b00e1142e285801c953719343564a978b962de20c4c4ed18923e6a0c0c189000a0602501ca9518fe280c5aa4a95952a33c40e08b9a952b070c0e38b64951f0bb4904816b106e41ba541c3df24ed29f66f3839c94f7137c22c8a7982860f7c7f34a77882e0e8a534c50b02ed29864d6830513a5273e25a8fec938317e42f984709123399c3e28890918300848f448b78ac21a0e1ef86828a2305dc2fc85f30a22493a458c8c1116210dc45b493d8a9a151c49e4435939e270421a89c492c715344b149618aae152c2a8896087631f3c00e83b101ae10c252fc13510011efe6f88eb5013a11bc7ec4763a0263eda115c22b19d9199639187ac829f11ac82387bf029e23c4816422b8ec608ac67f866514be33dc09b841308be14d252fca5f16de29846824a5f8ec6022c52f4a6194d21e4c38287910e3a19943b18a61045e3224118853f045633fc6e98009219a45046234a698cca297c3b18a6100d608c41178f9b191214fc3b1822b19fe0f641ee8ce11a16266c8da914116de34140f08df1188e071c08f82ed119129863328763045633fc5508aa300e629847cd83dd1a1623ec532d01320a129863b18a5f0252311c0458b6f045633fc1f684ed08ae044c3328aa115461e443c98e670e0a11fc20283a31e62404c64488fb07aa34146e98d0b0ab200341ee875e94bf1d8c1158cff0eba4424037807116fe33dc623811303ea14fc22b84ed14be342433184810f4636dc2dc8d0b07d6441252fc7630eba33dc2768b7f0a7e4424623822b19fe2a845518de3191205ac176845700e207d4037811307da3f543d1847f080a0e8c52ad0130b020f52529c023043638aa47dc56920b51d8e682876319ee2f9409188fb1a12294c2758ced14aa0ef467083d91f361e443c78f1b1cce1ddc03180670002008c0fa8e431912342c2958f310ad216342028ee094ab3cfc1ce8c89080a008c77d8e3494a72f943b18cf7024608ac67f8b6f003e40f438887130e0a39a427580e51e0a057c012813f01264352528c5af0b5206cc2a148fb93ca33b23b1cced0cca08ac67f8ced061e1d8a332c9e51a11166e78d9210845733b41ed822b19ee199467088fb17ca266c5b78f9b0f323aac2cd8c471437046476b459b845633dc67683db0cca338447d8be513362dbc7cd87911cce114450d853f0b36215250dc129100223c46848c89201e00844cfc00d2089266e04580d891f723ec4cd8b6f045633dc3328ce1133e1c4c3d4917f13f71014764499fa076008c7a08c8891f7266c5b7822b19ee33b426a83db0cca338468483bd071a106447d87910f1e3c6c733878520b2433c8bf84a7191214fc202915f188d266e67683db0456410c67b43f78eb20e7a115cced1336311c0a184e307b6)) (q (ReplayFast.packedGroup 6 0x14544604dc18ac6115c17687230f1936f611282969b6318ac9244da99f56133a59ec5290a462cf213bc6a50dc108861108251011a0fbc13b496988be413a3eed04d082604dc3ee8da48e6707d439945359c66104c09b8da512d214d26d1c16b040615847d391ca9a7f3c2c82f825107de1e843f28c8f0c92380c3ac82c1055e0aec2368d348ecb3d7c8a346f1824e1d9230ec515118d0a160ce81a302e618742ff428385060a1437841ab8356380a695c56b07a9186630c8ef699fb486467d479799ca13b43cb8bdd0246008c03187111e3639bc38287911c6a1dac7cd840516ce3b248f3479799ca33f467284ed1a7e1e5c8f383f30f261c143b5808b16cd1e5e67284ed08e605e41de8b6703c213ec69585cb0072039467d887d0f2e37dc52280a913be05da69fcce509da11cc0bc8d3f19b20ef45b381e109f634ac4164d3f80de044c67283d90b9633ec6d187979a7e0e8c67c8f31190207d4290851519ca1e5c39c8da919fb16fc67e47978e121e5c3b58f9b16ce0ef48f34da98fca0fbc67c88d911822d9c1de8f271e8a402c09487d701a605526d1c569080a0e646afcf35031134fe69f8aa116cd34fe67284ed00e6044c90c8cfb1e6233e4640876b0e061c1473387931f3616fc1e18cfd0902195c82f4d398d6e13fa397c37b022e23f20dac0e50e5e1cc20d7c1af036a007269bcf1108360be24c0c39508a2260269ac155197934ce08a8e1e9a630ef41c64d2b945a33e40e481c71901349e090821d00cd349609a80929a3b498c6094d1b85623b1219fc33f214513c627884e919452ede0268a7090032edc03d412f825e200268ac2b3057e0e2a688cd0b19ce28946be4d0b943e2864680435399ae30fc3b98cee85e70d4c17946298c4e18a437442b99cc60354265403b857200ea684c227223d1e361ca878c8eab0c7c3aa46bf8d8a1afa556c3df24652a2663c8aac836f00dc0db464b8c1a192a25fc3fd097d00f61f3803c8bf72a242fd4d05822a47e23ebc9e90fad33fe0a98ef086570f94195445d89b2117267bcdb72209006601b801880770ac401d4ced824a4662670c36d0111334e0ff805c99a33ea40324ccf8e3a373c9294ccd85da03e2665d16503052c2e7b58e6c950717642e68d8493c317642e38da284870fb423482428e77080c39d418f831e00724cac5d317b5264e7dc844891bb237494188e08ee7137c541476f8fc626a23abc5d504551b8665d8e030b51192e3708b0e8c43119c86b45df8bbe264c35e898e8bbf1b0c36789948703323c1cf42cb8c5e13d44f042938d8a0b2c1c087730ede1d5c70e82930bbe1882171c2e31615111e325868e888311042218447131126a623583ed135133261de8542998b01741118d7c9983035494246ab8b0a1aaa24ac4951bdd32fe19b810284db0b74136838a86770b5419d838a8c2318445874cbd9f86022265dc5a9036616ba65cc899003932c62b485a895b7084401847af81162dfa23bc47715b61ebc5e74c898622237259ec56907de279c34e87e4925b24b45a04b0b83522c2a20ac41524d528066d2840d1cbd27fe2318649093924b69408121167a28044ff851f12592b3e33786811e6214ac2078acf191124b65a485cb168d217626d885c879f3b2420584111a3200cc1de83cf08c60ecc249892d0bfd0ece316862b0765329e65d9158993b1014226435d841a0d72364c9f313ea1b244ea4c938a764812648c69d1d4d0cd62098334991f404c47d4c89845a44aa641c13521fd31e6097822500e5079615d82ad03c912fe25f90c2989f0c041a5475f9cce1d7c82a84809893008481b4c4789aa11448544c39a4fa09ea61bcfbb1e8530ce0fc8030881b027c2064bf188460eea206c1390542103405f441587a6105476e4bed896e05521dbd1331ee63ac201ec03d0a7a0eda5f4c3870dd12f967518f8097ab08a48264bcd8ad244ea5bdc0231ea23e525bbc4111d492dbe28685428aef115c08e84e7072a0fcc3c88f1b1cce1d7c033857723292146428840f1d912d7e1d186910ec52d6633190be969f15a412885af0fd22c9626083d4964744ac7bd81730b1a19bc2ff4b1d877e216258bc1fb1c552c4e25887d884ef021401a8277222a49f2322c6d50c892c3e170863896170dc48e741038206389206bc0d71b512c2654d8e110b152bde0ff92ae95cb07e477e4597880a165a570c07123be01ba56fc0bb017a0a8409e4add8cae42fa3c6c56307c21e32544c07f11b129362498ac893b7236403f85fb12bb0134577428d880a03fa144c289051a11ac85948f38cae39d2467c20111e522a61df843a914f01345074745919e114457445fb8bd60aac31d85fb056e0ae402680ed141e03942f88543077e22a42a588a68123013451d85f11592023449780431bc23ce403781f5044a2bfc5388505022601ec34b816b027e442452c82ed20de1d1438f8e7301222b8a4a8c9670d7e276a498d1390e1921d60ff8874925f0234038460589b2389a167c2cf0c090a1e1448287125e0c4449848d9809a2a22467c289051a113c22b90b314b11d8e29387628ef329a400e45558aaa07ec1008c7e88f71de45fb447999560804605447783fa2932040c36706ca020223ac47708f611e423a88ce88ef25444ae847711b11f863f082f71ea511ee23d88d095b707ec5264ad79c0a2b5c0918bbc95af) (q (ReplayFast.packedGroup 6 0x3b722c0c04d14be0f641d288c71f361e4438e8581025217640068b3b14d630b42df8c87191e48246404b3b87b23e6c3c987050f22399c27683a51f2a2cec5b3d1af140f101480a458187b20e947cd87930e0a1e3c3bb87910e3a231c290804d14be01bc03985810bb20034503802b1ba616fc64a8a6b190e14c41f787e50b5a1b8432787d700ee1d64200c4010039281e02683a5140e16fc5b64a07940e0fbc3f28c8f0dc2193c5b38759241211b459d4ee587322152770c3ef19ed3b7603083a502ad3b462e98d909d9f0e8c51184050ade3e0423f4e918b96321258ac7930e0a3e5458a4e71991e231a6e0c5d918fd368e7e38c8707de022c5508e0503ea33dc6164bdf8bb2172c67949e3a43a278a58ac5cb16d509de1f582769587101442a4a2788d20f523e2c11f1b81160e1f68f6682af01142c187c5162a289c03f8bdf02ae174c610415787b23e6c3c987870f1e1e143c88e6707de2924276804d0ad23cc448083d5080a3064227841d188e2b0c0ab844899f3437c462846b029a3ed2513cb15008a160c3e283d9072a2ccc1f790e30f221e3c3bb906d08323c0461085d317be09442b0900f21022aac2278c19177a05345139192962b01142c18c110f8b194458a87c507b23e6c3c883950ac22aac84085d31882450467c402f81ae00ba58ac7c50ca239c23e2c04d0f8a0fbc3288c491632340458a8ba90116402c55086d91c752c5687187991d56320c58a4c498ad208bc7714bb59d564402591c5c71a011f160718d908b0701142c187c4962b44040184a27a1be3ed24cacf31082e103c5da8a27045a2c8a47bc16923a9160e3288d0b01c7378c47b8f3e808b01142c18995162a017462480e2962b01346108a49157128761878b34932b160c3e2cc230b8e010c5ef47b39c8230aa2c1c0450b061ecc2ba88fb05a51ece3d9805d0f8a366481188fb17511f163d9804d0f8a01343f981dd143a38723e2c03f204626523d9c7b320ba0f6427983f30f221f142ac8137209a104c6d2926b03ea3e3a3d9c30f009a2c643d988fb077d03e638e8dcf01f1291e2b48f42932b2c5470e41dd811607722c1c0450b0616e42ba899518923ab43ae808d0ba62db24cad02f16ba23ee03f8a468b0701142c189951892368c03f88fa9b4741346d1823502763c9c90d4da3975e291e0458ae0932b160c66180430b8e32122c1c05d209a312475682291756171c5b4441589c61e021bfc37f04560dec006432788be0712141c5830829069e040826c8207174c8df40458206368c767899500ba0114071cb3300fe03762e98bde808b291c27683950056438c74880210f221e3c3c98bdf064e373c3bb87050086038c06e8c95008a069c14149959d9e040c6d18ed1165e01fc4ca4ed198922f22767c1031b463082392c561040e1c92762c07f1e4e468c5504da39b463b0e03f8ebf95421ebc11a4e718ba633c26d1ce7100ba31245d483d9072a15846d185d3238e46a45b48b4715122e8a6d1cb790ba636f45b442838506368a738c05d18922e6a392c663073a0e7c20285150e4a09f272cc57307a9395e1288db09ca7198c7294c4da19e0032586c405235d27a61f589e91c89288e1d18a771ce123ee0218bae8bbb010c6cb4103820601fc2ee8103120e2ccc871878f0eee325429880430f42308a2eec10300fe040c4838bc9165e008406187010eee325429880430f423052154c2a90bb91fce114808d1445040e3f9810311f629241ec8f9b0f1e1e143bb87911cce13b42b4804d07de1f9422789011832107451ac4a5074e1a4c29885a892031f942278c8f1f4a0e8c56b8e5691f723ec51a83d91f361e3c4808b0d01160fbc5508e0503ea33dc6204b0d92020f647cd87991d5613b47a390e092030f647cd87991d561e3c3bb87910e3a399c276808b1e4e3d143f28e05022604fc2278901189928d61188aa091f713b41ec805d077e23ec1ce8f9b080a1e443c98e670e0a297c23f8125001a28d45bc41038fe630440268103009a2c340f08a03077e0e0427984fb12891fce75f87f31846171c5ef47f387b20e540268ec300ba3e6c3c78e591a061fcc6208fdf1fde33e23f9c7f30f2139661ec8f9b0f22373c27687d50f323aac3c88e671d8a31d40978d3b024a438409f90471cb22152762cb210f1e1e143c88e67235e2ab42028d9b15420e8c1f68a549d870f647cd87911b9e01746248bab0faa2da2760c8c521be3ad275fcd930b8e33c21bfc37906fd23ee227845111f633e47488ba29d4f1c0c39a8ea58c3a060a74ac67b0ad229a42c34dd187d6279c6e883d4865f049419791449d23438c7af8a349b2b022c3f2806f089e412a081c10319e12fce2ed8d9482072c34045802d07de3d14550806f1c0a2fcc36c84b7020631a46948ff306f20bb413688428fe7115c3f94e8b840a019a744c21f24a119be113866f20bd3a1626d8e2a9d0712c426086ec9ceb118423187591e85399635284fa9cc308b4567858c9cbb08cc2c44e4380f21d020c0d14920dd04c60dc8180814704c40518fbc9c7700b47868ff2863b0bb40b5831c9c4b176402e4e1f880a311a70ec7e508c2118c707c759118d07767ff83ef201600b47a286d91bc60c3c0aa82b101920772702cf450fca04140374dff8caa0bfa6fec45109aa12026f3cdc307de0e7c1ce85251921376e29888569b97) (ReplayFast.packedGroup 6 0x25a427c867d0c5a3aa20dbc56902ae011402d88570a56161c2958f4d148e15a40db838f06fe0fbc3f2830f091211942468c1910b2138c47e48598ad214ac0db89f690af055c026804510ae2cf47a6485782ae0134022805b0bb21754517822b0fca434c52342e788ca1f920dbc22d245d055e02d81b7074a055c02282e7077e3cfc298c5cb18250b9e02d81b7074a055c03f8b0c836f0e940ab804500b6218c01f85bf077e06dc79f85cb184d06de1d2815707b23e6c3c78777219614c401f83bf0056016c17387a1036e172c59d41b7808a14c40db825107de0e940268db30d52140442b89e90a9f15bc824839c85cf0e940ab83d91f361e3c3bb90cb007e0efc3c9870509da016c049885909f64004072804b1016153c1734863874a055c02d8995190e010c4314859877e024c42c4995932a0e940ab805b14d601fc5144a6b932a0e940ab8a3380b629aa4cac3ef074a0f647cd87911cce13b4026804500b615d42b48b2907aa3cc4295802d089e1014697847d235e049432b899522b20274237822d245628cc82446a98d521f4a535c5cb14d52cbe2ea8b3896530efc79f8b34961b17645ed4a3588ae481a515c5cb184528a62e58b34944f16fc68549fd88163cc23dec45f022117ee2b68a26873715ac90241319e06011602d8045026217ec1cd85cb179d0e6e02d81310bf628ac514804507362f245868bd10ad217546648bd28737016c09885fb145628a41d287bd13fa2f2c1cd803f1ce128762ea8bd293fb451c3c7877722660e6a451c5d917851ef62fd8131008a016c2df8bd08bf70e6c02283d91f2a1c043bb906d0832432c29887050f26172c015813100b617ec7cd85d50f7a1e8459d8c1312d230a23dec045073600fc1d283bf038e016c0f0809310551ece60f830f182d17ee022839b1f2a0f6438087770e0a1e4c2e5804d114604c402d8c27149e44cc7cd8c1d182a117c1f683d51f7617543d9439b8f7a01fc50e839b07b2139c1f987910bf60134098805b072a3b9c51783ef146a27f47d28bb2946b15a41d283d5089e016c09883d909ce0fcc3c787850eee2f748458a34943b016c0228131190d27f67338aab235e1564202913507a91ef61cd83d909ce0fcc3c787770bf60134098805b074a27f450e8b0d166e1ef47388b308f7b0f6420e87bd074d2876022805b0262121e2ec8b28873738541d283bf0262016c2fd8b2f13fa15d40268edd0fca28742318461166210ac26d841d13ba121c3ac839a9dbb3854022813100b616fc59b4e9180aa256a70ac5fb00fe04c4022805b07b20e942df85d90baa2f6c5f1822b0ad20fbc52387e520ba1b842278bdd21161a4c26d84a51c2a49e2643c5bf0bb22f8a535c5d917c1218e03f8b368bf704c402d85fb10c601fc59a48638b9601122fdc131008a016c77385cb17c104c6301886302622c345358e911dc20fac643856913ce096476e804507b2139c1f987910bf63c6c1d2911303ea34fa643c86302623b741ec84e707e61e4478d8d95190d3b760988863008a3b747488ee108be172c6438b0d0fca29aa748c13110c601141ec90910f2e10742df87910f1e00045358f1b0eee20541d385310f42321e03f8b5a961b16fc0224a6b80fe2d72098c1311d223b9c431804507b2139c1f987911cce3c6c535804d1dda320488982050b7e003464390df191e30b458683a29ddb0f643cb8001198d04c643180451d223b9c63f813110c601142df9091190e1e3c3f2878508ca2ab46164e9190c601147488ee78bb201120c4c1230311368e1ba8320808b0e946d180449dc301fc5ab4edd80fe2d5273ccd3b1642188a73ac6930e3530d67858c350b0d043e3c8812b021d368e431805c8ccf199c3744d958412444a664ce750fc93256339858692e710644b94b17803e2c5a622c1b904c243bc02f4c358d0a08ca59dcf7118352c56093926c957b15a43034a79877e379a0d7c1af199128162738a051f35238e03f8b9a919b28b4620479787b2238a02dc05b1d5a1e5a13cc19904f2397a422c3bf11991e5e175805a86a71d7471980530fb904c62df8c81061e321a071ccf70e01016e02d807f00b63b7407183a5118e1454328808d125e3ce40fa85cb0f2d038e03f89071b7a1944046892f008644240fa8abd07b23e6c3c987050f1e1e442e580e31f2a04c461a40e396923b845d7405b874a016c76e835301c62f7a1a9ca7915421ebc11a8a79011644243d78aa1005a01341d2805b1dba176454984f3001a30fc1a982ed07da402486a8a551be20e8c53b8845081e12c47db4a7980b63b7453c8bde8f2f32cc3cb8b9c94f30e94463851500b63b7452f85d918fe2d94006802b1ba61c0c39a81ff11811e5e0158dd30b031c0c39a88c080b70f641d28edd00b6320c0718b3b001a3e6c3c785cb0b02022c550910903ea310c7278cf707de341a2c0c3d91f361e4c38287911cce320c006812516d604c4621914110aa39e467d41318e3a4034866405b9dba016c75f83d90bb23e6c58a8e9080b73b741ec8a5f009a16042768f9b0f221e3c3cc8e670e6a3aac59d800d1e4e04a4098805b0b7e368a02dc08b005a016c55081f514be003427685bf024a311422b8a7919ee0fb43cb4131954207d404581250b2215a47a2906907de1f946ca86d91b4604fc12a89e7089e0d840b18ff30a2a0c6c0984b3b8bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44240cf89e71fe6077c13682b105ca3a0c0aa419f94be0fbc0168e3920160e940cec7e50ad20fbc4f387ef0dc2323c788418f814e01141d28bd9180e2f1c0c7819d0ad20fbc1ea8045180e2f645e381c3147628fc1d2802d033e08cc33d85870a421b843eb864f003a027c3ac419f980e27bc6018c0d09d218bc28088651d220b2a0cecb2d118e00ac50585150b01063e2b483ef07aa01146018a3b147e0e940c7884920be16243708c050c921b5c20e84d30eb20ff44c5418f808a3bac60184eb180e303428086350c5e263a053cc49031d00660b980192456067c05380ab015e278a0c7c045074a28fc51d8f010312011403d8c03180e28ec5ec8a3f0ad20fbc1d2802d024a0de40ce81d911c61f2c78682eb031e067c44c81710b5a16a44b087e30d4a1b6c36a8c051fea136447e8e431c75063e152829b031e0a9c055809d0a062ee2175c33b07160b840cf889912c107660228a3b147e15a41f783a50dc2055c29482eb1a6d06760228bd900f60de46038569074a238c29487cb033a07641c588d4833b068c0ce829b11320e2c49e897a8a53011451f8a3b005a01ec2b483ef074a14a429186e102ae1f8c352869f180a435c26c8781013e2ee465c801d031a48fc2d6817100f23fca471cbd911af175c60648d592ee015441948d391a6154446b434f869e3e0a39ec11300d61cf441748258c062d8c0e18b528fdf0e8c2c386170c921a2a39ec8250622209a1d6c3ad03ea024602283a501210eb60fa8045075a1cf423b8073026a00c4674820b19511cf61d680450e7a320c6198ce88e7b0eb4310c04518110eb60fa80450c420eb452f807b03f207fc63e46218ad23b8a301ca2d19ce071c63e43d9945a23521d6c045178e07dc5ec42eb8fca090c3104091812224bc60481e98f4218ac69f41578576380c39e41318b9629f202dc9ff1f810116022860300b5011e54e815718850116022804705d5011609880450b960f641f981e909ce238a022c7911e3604c4023805b008a0eb46938b74875b3c6c1d64045808a07a43c88131008e016c1ec87ef142e03cc3cb8b428fdf1e4478d8131075b365402d4131808e0e9416981e9008e0f641d6879107e604c42738b9c875b0114023805b07b20e540988b9d1e3628841d68b490f2e190c0184797813a09644ed821f0542055c915852520c10eb638e8f1b023a0eb20f4c04703d2172c2e98b6883d3011c3cb81e91e9201120f4c047021e0f6482081e88f2f2dac2bbc5d9175107a6023805b074a07a42bb87970fdd205e496811d157d1e5e169925a8aef07a402d8577102e01940008796903b04744964797808e016c0918115125a0cd486f8796902f082402d45778aee07a23cbc797173104c6023813083d3011c02d8045074a07a440b806702423c0401848179e022b6c5b541e980b60e94023804503d2048c08a892d1e020cd45ce41e980b6019c023805b008a0e9478081fb16d5043e5b285d91735011e03f81e9008e043c00645778fde016a023c04700b60f649348d26821f07a4023805b008a043c09181150aee0cd42e58c408aef23646998a930de5043e02283a5021e370c40b410f83d2011c02d83d9072a172c67885771f36043c62046f3805a0274915815683d3174c023c07f03d2011c2df8b2283d301fc0f443a981360a420f4c0451e92011c02d86f303d216fc1d446f3808a3cc420b840f080a14ac023804d07b216fc2e38cf115323dec6af4613824e00321d4c12319e107a62e3804780fe0134023805b0c26341c0f4812302420454679800d066a310a0f4c045009a2a741f7805b07b207a46e184f307e61e443c78da51e361ddc29280630de621620f4c3ef19e6016c1ec83951f36331c3c8878f0002000c78d871d0eee0ea403384191ee233ec67c8c43155607a477f46138c2601340238a1e8c270134023805b07b2184c40e8031042204849348066903b01146e1804d00b60e9440e81131b4a104c20683350a4a4764731811514c60fbc42c481d808a370c1d28817882638cc09c840d2372014c49f881d102d184e026804700b6184c09188578bb23642309c04d008e016c1ec85d91b22139c0fd861307e5055e17b904922bd011e0228f49008a016c1ec804702ae33d454f84e707e61e4478d8189001a190e0938e8a83133cc420b840f1ef614ac7304157808a016c1ec81570ad23cc4202852b0b0e195c0c48a930399011e0228f31080a016c42b804703f6190c4cac123024234b2321c0670bb239bc77c8d92808f215c022852b074a08b4023839b0c8525be4b780848c870114798805b0c86048c08a8b1118da0bdc8244643808a3cc4202805b132a2c443218748932b01141168acf008a3cc4295858d0ada412242bc04502ae15a429583ef10ae279c0e648578ad2161a0e6cf31082e00b41f785690a56192434590490f9605cc9158ee31e1a02bc0cf4157808a040e2b4822d1dc503762ec875680b7215c02d80dd0206011406e805b074a055c021807f1e02309a0abc0dd02ae0134022805b039a171c2e18be1145e08ac2958c371e6107365278c2717c614ac79885db1f763d0c61541b79f76390206ec05b008a01340ab81b7039a30841d28a4901ba01fc53c4863866a3efa42bc07f10ad2166209869d16e60f5242bc2eb02ad07360ab81cd036e28ca246c41313fe2802244c3eb08be) (ReplayFast.packedGroup 6 0x7405688ac851b01340458aa11e4e3d148348cbf04a608c41f7900b039a0a342ec899b00fe2b646898c571fe60de417681df05ba210a146c07f051a266c66d428d80fe0734045906904a63d143f283ef20160134016828d04ba3fcc27481df05ca0b741d98e830ead0a3603f81cd03ba3c9c045828c87030e041e743b397da020a04cc099009a0e041d943cf8ad20f541e78619105d0ece04c807f07de15a476483bd07aa34c401e83fb0c41026603f809900ee0ecc0118581061e1dec301807700fe0ecc011877b1f121c4c3d4804d09da17641878ad912011dee187804d150a335c6998c8f09da40ec1d18e6f1411160603b83b30b023e2478d87910bb242446ad45818766008c03f8cd923ce138c3bd8e2a876701fc2c040998ad237341f7856907660b9c03f83ef00ee15a404c804d19b62b645fd8d531ab60834276812308a2038c74f90b481331764173807f19ae2f5c8f380988c5f301c3178c0c876700cc71c884907a90e061f383bd07660e02424cd19077a0ecc7c148458c1e1ba2337c903077518661f380331d9234641de85210f9a00f41d983f90c3219bc310482f87ce00cc2b48ec91a320ef41ea87cd07660fec7c187cf1b5610b409e82b11ef120966228262865f01dc5f38c0106f62fdc092856904ce09c419783eb1f4a16bc09e84af11f90cbe600837b17ee197427e8bf913a624ec197858502fa27323f7c37923351f5e5238d648fa33e946a8477b840207dc5eb473d8e7a31ec0fc8c8a8e7b07fc0fb800c88e311c45e28205191511c6100929c850f0a1c23883fd14fd1b5e451805c8d83080463d8211191518866fb8a3103be0ac421646038bb2354a2fec5d918f516065fd85298bb22f5a146c7e5005a0fbc04186d9051a0e8c056801d197214442608cb089d300b425b82b10192077c746447d8ad20fac42483d4837b10240de440188ae047484242ff8b1e414468f418fa2a2163a03bc077074a063c12c89db05971f942b482cb0b0e122c1d1418f831e0bfc3bd807685ff01dc200804514762f640c7847d11ae301a0c7c07705ce100402283a5031e23645ec8a8d03ba38720c7c045074a13a40c78a7114ea38720c7c569080213a40c7905d008a0e943f2846314be01ec29482ff0382160462f82ed03c20efc4994581874a0114274856920ba14a40e087e508c210ac0f083bf128514a65098a0f1c39063e0228bc703ee063a274c40103ba13a2281c4df0f0113a602283a50ad228fc51d83ef0fca41742308463180e30143ac842b0746291c20e8b77227a3dbc6064401880201dc27487e508c611942308045083a137c7f48c6114ba29643ac8a470bae319a274c7e508c611842b4905d008a35d45748aeb0eb2291c255c5d71af511f659e8a468803011403b856920ba3394173929118790d3e1a783a2875b1e14155434f8c92412219dc2431ba10aae1f7813f00f239d425541cd8116381203bc077008a0aac57181cd19c60e9417542ab808a01dc0e6807f19c501de0e68045074a276c03b8ce700fe0baa03bc1cd13b60e9403b82ab05d7231c165c3ef04a215a44f387a1191e038c0ab8e0305820abc69a42ab80fe01de02282cb00f615d403b81cd074a0aac7808b6318fa085c5bd42ab808a1f94227857500ee01ec1d2820505550b2e0e689db074a0b2c11381e8859707344ed857500ee01141d28a8d0fca113c0c48c7d04022dec5b182ab851a0e8c20280fe839b09642ba8045074a01dc03081cd020601747c487110e261c143d482ab172207643a342ab8fca113c6b68569051a0e8c2c48587080a08cc32b867b08fa13a46c042a791e6161a0e6c57500ee0e9408182cb074a01142ba8077020607ec3f2844f00c209642b4828d0b12161c119867b039a0a92146d197005a1f9429082ab0fae10020e6c12322261c5439c82a70046070c0c18515051a0e8a081c56907de279c79f852b02060efc2c3919703990b2e1d2804503f609647778b531f121c5439c8b530046076475242ab8ad20fbc3f2919713ce1b8432790131f0611c2153c5d719590a962eb8d7281ff048c07f428788e21444200426d82063ba479841b593820f520cfcc9d074506760e4812506f206d2071cf8307a901de1d6804507de01dc0ce86211afa35bc046806d0062011403f8b930ca244246548c6301c63e520cec045181235bc0228d7d15f614140488b9319d207241d288c70a2a0674018812506f209b4094819f18c601c41768f19104e1f44414426d918e01cc78c8844833f01146be8b9303920e944638515033a00c4035812918c60bb40cf8d7704860bfc1df8970833f13643c0419d808a320c654802110423e52048c3ef154241a4805808b0f5e094c71d823480ef0eb403b807f0122088c114818f808a0e945968c07178e071c7ca80211d4d029e360800c80ef063c52f87e5014e15a41f78045074a01ec0cf81e103b2231c290819d0f96279c370864f0d4a1f8c1368585050e01dc094834f221101de2c28a5f074a0fbc2b486e10fc61f943278521008a01ec4008471105e17f404f87d7003a00dc70185ad00ee20a41858826850f0cec73f838b0e7a0304155904884db1a943278073025211c42079014833b01ec2b483ef071e0dfc494858502ae2504143819c83b3180c4128b90833f297c3f2856907de00b455090691caa402c0458e3904a6)) (q (ReplayFast.packedGroup 6 0x63a118c56913ce09644ed807b02420f5469b8f0b0b0e19cc13786d522ba04f446941e9840235b401180650e2639a412884c10fd235d409f81231da9074e12c89db0399043e03b81d3013207a45a8810f178a0b9c1878c2f1012326a0e9c09900ee074c0f48b87046217645b0423183d2043c02682ca83d7024c1d941d383d201dc0e9810f146e013404c8e1c83a707a4087807703d60aac3f2804d0462074c2ec81f50d822a143428ca684631184231804d15b2336c3ac823085570f6c0108bcd08e23a12118c5db0fad07ae0f4810f0132013403b87e5061e118c2308ad51c1d07a608781e903d5074e0e381d283d71f94230846304ba15a461a804d0eb1074e0e98515148e03720f4c04d0399074e7ab8f5a839b0f9c2b489e70f421f9429d84611ed2149c7a7410f813201dc08781cd16a2074c7128b4c83a72d5426082e316ad073608781cd00ee32640e981e907ce15a412887e90e3604fc34984e31f0207aa0e9c10f039a074c0f4ce2518fd074e0e6810f195e01dc64c83ad22f2175465b41cd80ee043c0e68bc503a6135422882310dad074e08781cd0dae2f2c8bc8a1d00b907360e981cd021e01dc0f48c9b09aa0f6c58b8c7a83d30734087807714da013464781cd0132231a0e9c1cd01320baa0e6c1d3021e073426a8451228e1e443c78f1b0f0a247402e83db0072121c48185d91c5e30b20e6c05d039a03741f386a5196214ec12e804d191e090c51141cd839a01720e9d03d04a21fa409f87131cd213b40918ed2839b1764640410f8132073415581d3021e08045cc83db10b9043e5cd8023021e07a42ea8ba083d315a46e68b43157a342411f8abb16e9074e0e681d303d107ae1ed8d4107e507a60e682ab03d213a41978529038e0734155802303d20f9c04c8569147208fc2ec8555152239247ad816b09ee1c5438687110012009c0148db50e721be4382851b0a2e0f540bf81eb0e2e373422782cd187e110c21e839705dd14a62ec8cee865f02640f481cd055613a46c48a39047e155472487150ea20cbc26885290b032fcc678452980461a944d48c69152a33c455d82631a520ddc33d86ea865f0cbc274c3ad09e6071c26083e70ad209443f4871b027e0dd469b8d09230a28f21d6c3e7169e3622155c2ab09aa0f6c88e81cc855707340f4809905560eb42948a39047e139c0118b691f120834274452987ce15a4128871b0fd22c945d143ad89ce07a40e68529075a026451c452989da09443f4813f004640ec09184938e2639a476942ab839a07a404c82ab0926139c51c823f09ef0804011806509d31c5437c8eb9078a38aa249c25d07ce15a4128871b0fd204fc1ba84c109da124a260c2510fd20f9c38d85691649124e011804d2076048c38687131b6e39a40b183d51a6e113c68490bf056a195c18585871ce6038c5a242ab89ce0aaa1ecc11d08ae38fa155c1cd03d20264155832e875b08fc18ec02306390cbe0118a39047e0c760b582011c9238ac19787148557071c01183e70ad2094438d87e906ea0f5422784c11e22342415a8127042e42fc7ad865700163fdc2c341cd839a304418e84db039a0c740f48b0d07b6128401c83e70ad209443d087e90e360dd41ea8d37089e34241558beb0f62240c38e92091c5e2eea18ec1cd182207345868c0f22f217543d941cd839a114426a83db063a07a404c91470f1e1e1415584d50942024c1ec81e109f620b2155c03904a20aac83541cd89ce07a418e81cd09260f9c04c856907aa0f640f083ac89270f9c2b482510b5e1fa45928c18890f0f9c658897307750fee34c82ab85561fa21e7c09309fa20b20e6c4e70ad207a41f38099063a071c0e681e107aa0eb604987d9105a12c427d41cd838e0f9c2b48251039a1fa42d78375027e0f542608f1109da342415a812514790c7604c831d16650cbe1e28ede863b026418e8b31090e45e4597431d83d2026424382e388a21354118c3db0072094483587e905561ed424741e985c608c403b8099170607a466b8f890e221c140e08ed883d3008c2b483ef04a216bc568804d07aa07a46a887d122f2323c2578467098231546ac8f0b24de021c27b8d0f027a09c439741e989b60f6c0268aaf03d108c604c82e305d608c418e84e7009a01dc2b48ad919b6356c7c48c8f1f4a1c4c62b87a91e6a465218ec23101320bac2ec804d00ee2a147388cd8846308c417142eb809a0baa171c07717f601dc04c8b2b0a5201dc5fb804d05c62fe427691790ad20fbc12885af00ee28dc1ea8c8f1e1613040fa8227010e09bc19742e397f6073622884d507b609440e68025228e41ac6d783ad0f1d0a3612d8f88846313541ed911c839b1d946e9409980ee01fc04c828d039a07747938aa10fca07d4118807b05c6266c64b42e387de402c834825300fe08fc7a2813f02262934045802d063a09747f98381097e0b8c0ef82e5079d0c76629831d1a890e06016807f07de1b6427483b2851b0a341f7849307010a3604c807715922b3455c807701322fd403f8cd5192e008c1068d4520761c5439c85691a92070c2eb81831a9e1454445886a813300b403f83ef00ee013404c828d039a3c9c7a290692016022c3f2825300ba0fec2fe428d80ee0264712807f18f601341f78380813301dc146809887f709747f984e9097e0b8c0ef82e507660f3e4ef84b102ee) (ReplayFast.packedGroup 6 0x192427d823101b9073608280a700ba08a46e080a700ba17640828229014e01340068c81228e1e4438e810f241230b2053c10514be029a0c7ca5f020905962b483eb07aa090c11489e70399029e08287e502ca3e946ff8077014e1fcc39e8099031e2e0c5b88b3f05da047c5b081e1170e070c0e9418f831e04143f281651f4a37fc03b80a70fe61cf404c81cf009a026403b85d915b239c20e7c28719ad063e0b2804d014e026403b8aa71ce1059608287f307de029c04c80770ad205945c18b8516c228345b8818f082a2cfa0c7c04d031d059608287f3014e026403b8165039e0a9462a8cd7082a3542152c7e5039e37fc3f9873d050e176462b84151ab50a1e61d811f05da078466d81c703a72324413806b124d073e3f9800d0bb2344a0b2c077014e04143f983ef0ad2073c0e9860307de049402685690bb2279c6ad80e302c9074e3f2844f07de013403b85691a1e0ad455384ed01c6451c3c88e6706c1073e0268a8519ae003466c818f81c604940b2ce1f0745029e053825d048601346478a231f1600e41f3856903a5029e01c8165020e3e2c1f38099031e07840f185e50c9e192427d84f3050e08c450180a7071e18d415286c90cba073c4f842a5975a070c115428789f613cc118838f06fe24ea118c5690f963af20e6c47d039905961f3804d04ba059464782431f1600e42b48a2303a714ec4ef84bd0b510596082818f0132041c0f084fb03a60f9c7c5803903c6192432785e513820974026856903d232ec2d4858b0a2201ac1d8838d073208c4373838f019608ac0e0847502c908c649f88f483c70f9c14341d380720f9c36c87d90766144406941cd8b1238348c6418f820a0134087c3e70ad2279c7c580e30746161c30b8129021d059606e8580821f0f9c4f3846f0d1645743e5853b0a261e0c2d6801b021201e403741078fe60416087810502ca29d45db851f021e02640c78077020a325c0b281d9178e31f403d8211020d063e082810f00ee325c0b28bb7039905960878105178e02645a9818f194601dc64b81e103b201740b28bb7054e30c41ec813f01261f620c7c165020a043c6518bc701322d4c00f8077192e0f9c53a8bb70ad2089c7858d0920be038c65686571862047422b84f1217d05960b2810f020a2f1c04c8c7d00ee325c02e807b042207642eb8cad03c20f9c53a8bb70ad21f2c119858901c6063c6184165820a043c651807b021e04145e3812701322d4c00f8077192e00e41288daf027e018c3898e6919da32b48bc8ed5194904160878105013201dc5fa80771a922e040e3861d1c5904160878165020a28fc51d8ab882cb04140e98685179a09743f281e303ea059465341e38046019404c810f020a008c0e98bcd03b21a142b482310e29074e087807b042e041404c81d303b2041e04c81d303c2078c04c81d30125041604c810703c2043c0ec8105180e0a940498bd903ee208c3ec86d9055600e451f8a3b07ce15a42eb8c0d0cf63a542c38a5501a60eca155cc0714760a9a152c10f17b201ec10581e30132024a118c739199507a61a7858683c708cc41141058132041c0f0810f03b208040f48b91171a04145a0811d03c62d8c01180690e2a1ce416685d7172d078e087807b01322d045b185690bae078c5cb41058132043c08381d903c208040f48b91141e0a9c04c810f020a2e320f4c099020e078408781d9046207a415582cb19c60bac15242cb821e3174671856900f6175c0f18d728557043c0838ae304ba02640f083e70ad2038c153886a83d307a41188099020e078408781d905560b2c01180650e2a1d4417382e305d613641e742eb8046019438887050ad219ec2c385151b6a002c50542e78fca09742b48a39047e098c2eb837705ce2c146338aa5191e161c2c48345023a234a173c67b0d4a024c58986ea85c7008c03287150e720b3425542cb987a047401180650e261ea438887050e2a1ce42b482cb19ca0b341158e7d0cae372c2c342cd8ad219ec66542cb823a236412e8569191e161c32b8a4100950aae01180650556043c03d81270e261ea43f2844f07ce15a4119905f0b123ddc32b85150902110c1ae42ab821e30f446c807b0046019438987a90ad20aac6728b1503c608aa155c25d0ad2323c72e41e98132041c3f281e1021e07a2153c56907ce097407187e50b0e1a0433d915d154a14ec4b041058fca043c04c807b024e024c08287d884631f94227825d021e041c2b48aef1ada392438a87130e721ea41188c61023a0aac6ba8c8f054e0e8a155c10f18c20474011809903b215a41558ccb0cae19ec73e8d808557043c630809903c207642b4807b162a078c6c04231820e043c6b687e5013207840f4c1d901261f640918105820a20420f1c7cb031f0bb41198df1124d041e260810f031e02645968c07038e043c60183e70ad2279c12c89db013200e43d082510fca36bc29e853b0e360dd469b8d0900f6041c09282311772055409e82ed0562078c464418f821e02640c78b8d00460f9c2b4803904a21f942608daf0e36113c5c7813f06ea34dc091903b09b2342438a870d0e2642fc03d86f90f0a39a410b919b07f60c2c0b583c503e1063e100810f03d2043c1f382510e361fa41ba87a10a7600e483584c1031d08c60718c9522b9063e0e3802300ca1c443828dd3001636d428a8231044e))) (q (q (ReplayFast.packedGroup 6 0x1df43c48368873f320c03d83790ed10da607284df08910cfe22880fe854f408c4778bc682f705ec1538cfc862b3a8c649430792060ec2155c39f073a1db42838ea0854f05ec15385d91b31085e1de8d3107d2085c3b642a78ba605ea136c081060d085e87283b0831f1ce40bec709009505ee2178ce481d31adc03b8425120e01dc35b818f1c2205f407482170d2a1374342807b00ee1adc70888690b7a301c1bd817b13aa09c410285de842f01dc60584dd0d0a01ec12c89db06f6085c2c28da4842f01dc581868500f619fc1368cab042e177c325897884db14ac4fe901e81d309b42de826d0d2a01dc35b818f1c22195c0be8d6d180e135c402812301d109b603b818f02fa302c6b8844308a20cfc03b8d711606195c35b8123217e008c655818908c5063e03b818f045213942c785270d6e2c24155826d161e126a0c7c315031e09644ed817d0d6e01dc2de8af3054d0c560c7869502fa01dc2ba85bd1ada301c22884d70556089c662831500f50aae35b8b090b1e09b44fa85270d8e2c3c4f9418f80ee05f4581825913b61adc0c782a787f63eec89e858b09ba0aac1b482a687f7431c8be418f82fa01dc6058d71088611440c7833f844e088c03d8cab062b008c1ae418f8d6e01dc584858f04da14ac2938b0f08f2177a0bec17d0d6e01dc212417d831e138435b80770b86175441f837b1a720c54708841502f60cfc2ef904d040a308a0bdc6b707f618dc709864b00ba257c4d1817d02f627342c28978882b195c2e185d50d6e20fc1bd84e11b2604948a287ad1cde105419f846319a6177a19fc0cb0d6e0cfc18744158d6e0fec31b8e130c9601744af89a3094605ec611822912f10c5627086b7082a0da418a44158baa170c27086b704da10546c98487093627d436389f289371aec35e89f0890f1844587852722f91056270826d07b61adc228865d024a12044fa88030f461af438c89f10ab22c3c2938586868314ac7004315882a0aaa153c26d04e221a435d886684db0a9c18a89d2831f089c18180770b86175473c8dbd0d6e13f403b8227161213840c783770d9a1b1406589f50626371471082e5117e09d40ac80791249063e35b84fd00ee089c584826d0baa170c35b8c231b26048c4f7812b031d09b635b84fd00ee1adc1138b09008a121c2ea85c3009a1adc56b863d18462c8463a8d63031e20241a08bab04da162a243c6b7044e2c2427080cb054e274c340863488fb008c85f4475840a3332238d209106e299a237c6310fb1118654d86ad0c9e0f52220c4ff093510f6113862286bb19741ae4425884a10f42308ce6864b110419244639e623b8c3238ee888c317146bf418f831e1b3c3618918888735c426b8d78887b16f42eb8cea884b176c06e85c31a0505960b283d4882b1acc35682ad0bca18e21fdd13d1e610c3e18788690d7a21921f5c25d24590f6650c91dc87a3018440b43cf87d61aa20eec1dd11f5028e23080a285e70c2c17942a78d9a0a9a0eecfc703b90e361f68cf8831321c40c442b7856e0e3201dc3e50075040e23381028737148c1cd4359a32e33fa149c35905250eb62798a3c872f0974749438d85822452166c203151d09b61de83d0834317a484b41038142109203bc1a1059a09b433c810300ed0dfe15a8c4700f50d7609390be84db0b3403b8f3107de1f94324848b04d90d3e9159048868b02bc84e42cd8ad20b342c3432f97ae184c66b42cb85960aaa192d0ad11090b2e36582ca863f0db48c3431b85b61ba218bc4e323c50c4e42786c510d10c3e36786c310d90c1e1c58e7f22c10bae055801c85cf1bbc73286e885c718ec37441a183420b36295807685971b3c36989d685570aac4f886d113a50aae36686cb0d8e2742153c6bb0d962752152c14b064108c6316918083d307a453089b883d307a418d8311136107a64ce830b1345074e2a9855112b5068603b8f410342074a0f1c37506e216ba0e9c3e70ad2279c38781e8839f0c4c4748c8911bd047e08f88d2831f243c35e8912823f155c2a98916820f23e4472830711f9026604c89750eaa269418689b2820b259c4a886bf0d8e2762071c0e3020a26b418b89d2820b0c9418f89a281c725ac4c8831b12f1029e85790dd1cf502661bb8a4b12e901de053807701c602640828acd15923872082c18f014e01dc0718d45014e01ec03b80e3192e07fc04c8b811a92071c08287e50fe607840e78c531bfe047c08341cf8132029c03b80e3020a1fcc0f08cd50fca0fbc03d8c97170235240e3846b1a8e04941bc84d90ad204a446588d1071e1b8c36e86e11fe907363b8853481c70414071810f84ba17c429a40e3820a297c071410785da074a071c10f020e00e40828e3904ba029c04c81d903c23e2c40080e30486073423381cf06fe0e3c414806b1195038e01c8f8b07ce078c27d864f0c9208c4071410f820a00e471c810e81c70dfc1c78d8f1275029e08280a717aa0a942ec80a70132038c0268077150a3872152c0a7013201dc071804d15b23872143d0911ffa4822071c105014e09740268534814f041452f8077014e038c082805d0fe617f20b2c6551d69038e053805d020a01340718165039a03720e7c7591e15073612e8f8b08ce090c1f385690d4a16a43ac853b1445038e08281cd07ce3c2c053805d1f1601342b4803904ba1fcc07181e30c9e) (ReplayFast.packedGroup 6 0x11c62184a721ee1ec2023c04519ba0ef43b6803301de38bc05f850f008e240a05fcbe1008a33741de86b90472260a05dc04f01760774115831713b6016e1f4825d0072266c09b84131b4a0b6402d83bb1cb6141c2978e070c36030492380bf1032031c45a8dad08290c5e75682d283bb02ec027817b03ba0c5c153899b00720fa490a83db06660e047cd87910f261e6473387051d56433c0068c8301ca286c02588cd038e30b2199c3db025238bc1c08f9b0f221e4c7338787219e0034478890301ca0eec20c8d0d05b1077605d804f02f6338c26c84fb03ba2d8c07288b719aa0ccc61e81430232286c304872b03b2399c6418c4c866700e454689db02520274039837107462154726850b06660a8c3f0437199ce0fa4671837111e231f415581e103b214641cc895886e30034331812511fe24420eec99b1542022c66a841d10be0fec1cf40f3800e267a05dc04f017646f40bd80bb07b6077402780f301260ec434c87d906e20ee4217c13915650ee62e58b69208633c21d8c04516c20ec44048cd7066a30ea1d8c0450fda2d82079c17b009e077405d82a711d634c420c84db07b61fe42e58cf104120cfc079840522be3102079c0f30f62129a1c0c5cb16d10a9e022825b8b96336a05dc1dd009e08ac0bd8bd90176096c33e8b63151a276c2098335027230f422989ff08b2050c08a8e3f1402076212dc17b009e077405d809316c62f646718451024640f438687131cd20e041ca83df115502ee5ec80bb11d6335426f841d066a096a05dcbd919c613ec05d8209085d02ee26c812319aa107405d825b9fd230f205dc12b013a2424959913101750776027817b03ba0a9c1d8800d008a23ac5eb825b1a4d0ec68de820907b6136c2e587c316d10d4e31583b8854f07740068bd9041204841538b63012639b43898e6906a60e0622d8cd486a72d8c4778bd8832736943fd8413025a02740c942a791d600345ec81210412019c38687850eee33545568c3d19ce3e1c5588cea83bb07748de800d031a48520eecbd904120034671845109a60da20c6c209028b114426a836881470f7c2d8404f828a028c02785d9008a35820a2c145133605140c680a30a0a013c2ec8a1f16322ea41f380e5209a369420981f50a2a016c0ee805d00960084410426d8826016a0c6c145014605ec02783db0bb236445d48f9b01ca1e4c3cc87051d56012c13081dd0e62044c09290ff006105160c688eb0289083601c83e920fa488c7cf8e76831b028c02791bb009e028c42b804f028a0ef4019817b09aa287c1f387cd0246386c27d87cf076206343fc4145828a013c051817b07b617646108b171751077651689ed1751051602784db02f5028e2e9804f82f6028c0278145041a266c1368d7d03ba47ba136c4fb1a96107426f8ca90a0a2bec6be839f0386254c4ee85c100aa360c7938aa123460e02106c0a302f6013c0a28ca91726070481184df1a9608345c980e5195200840e0804b0e061cd46d28733209908365c980e509f60fa401c8d7d03c2251443e820d12b20e640548dab0776396c459420d8a2a074c88b83a2828b05141a9899b1a96107426f84fb011600b4550910707f601ec1bc826d138505165c98d7d0392137c072804b0e0e39a40a28d6f222201ec8db834318c50516641910100f5013e051817b028a013c1538d4b181232a46be820d1ade137c20e8fe90ff6318a106c1c307be008c81d870d0eee083420e8547074d0836011820d1b6a003c0b490bb18c600b471742a7809e352c1538b92809f128c4758ca9172607040498c09041a078402744a3981232a41068d6f067e101425183bd074214547c28d7c89473024011903b0e2639a40918b930126116e22d87d8890f07844114145814630240bd8145090e352c26f841d1fd2318c24dc41310c5121e60485051afa23ac5c9809303923b6438387d91cd204fc76a811518c6104c1cb4145814635f42e0817b181235bc2438d4b07be1364091845115f22bd40fd8749067e1c34389878522721ea42b38565228a10748f981bd094a05143fa8640890f30246b784d90246121c01983bd1afa17046c183e70f9a386c27d87cf076206360fd8749067e1c4c2028e69074231140c681911255121e26c8c0902462e4c049903d0e2639a43d4917f080a0fa401c87d9096e04fc74e815f0062036c45a91da88f31f3c42d80be86d3049c1b443fba26210c41d1819101ad0e7e898842b01520e8a1b4d0d90de102a62f489f8814705ec1fd847906d2173451280a308262e4407284df1ada0e7c27d8b9101ca0f9c0f081d910fa00e46fb866f0151028e5c880e509be2bcc57783690746145424d84871b864444292807b0d3a1e0480380a318c1126e5c880e51ada0e7c243cb9103b201740258021041e1c2202dcdc30746149434e813705b23d7402d4369877e0e7420285cd17220da46a4447987f617345128af315de0242221c0811cfd0fee0bd83fb088647c404982150b9a28945c883e7003e1fc438a86f90072021411f9003001e05a485d8e2f18c1118e1ea83c10775110e8f883fb11d605ec10a85cd1ada10be4fd833e882b1ba43f387e887f747c41fd817b0b9a28946a483ef083a137c7f48c61066a440a1fdc17b082a0fec8f8418b83163c3a1fdc2150b9a35241fd9112882b17346b643fb8ac224c21b4d133083a)) (q (ReplayFast.packedGroup 6 0x7404f87cf24de3ca41dd44e3844e097409584a71bd63e0c828448586ae164424244e188da0eca242c3e9007212dc3ec88b5003a129c1d980d50909129e09584a683ab16e40ea44a78292128e1f480391d9a38bc7928485926e0eea0dac3e90072164427984fb103601e4476846d02aa0aec1ba89130b3a06d4486446d858203541bfc3bb036b150424281b482cb3ad4329816483ab07541bf846d00620f748218f9b0b262efa236c4731e420fa412e83dd16be0fac202844f09ce28521f5c5fb16be34ac824424796be1d8c123437f88e63c8409e83e90072164427984fb09c6206c00e87cf07760dfc03c88b511da0dd42cc891286ff0fa42c887e920ce0f040da41d58b22075408981099d9a027401c8e2f07d224dc1dd82d9081e10b415e81490f7e04220eac1d509c2231432984b883ab00e4717859107d20f7404e84f307e61e4478d8da703aa141c253803106fe10141a041d5807238bc2c883e907ba13cc1f987911e36369c04e825d02e207548b383eb0d42093413392a10a560bfa0eace2f126e0eec04e82b1055a0a6c0ea842d1a4617d42368eb70945129e2c883e907ba13cc1f987991d561e446e78e670072097428384a71fc60d02253cc1b179e129c6fe4341874629a41a08a450179141e15882af1ec513a61f480390d321f6412581491ec5138e23984fb09e60fa401c893707760b6423c80b501ca21ca251c93707760fcc20c87910f1e3c6c3c28da71c4e306a226d0610461112e2078690884316fc02e43d787ca2d7a1abc5b900860f741ab892f0ca2023479c8225193e00c426c910918b10d5e1ab83dd20850d5e2df8bfa828f128c1eb814706ae13b40728a2b125e023403782250fb2044c09f815f0e5639a473387950b963e6c3d28d3a86af051c00f84ed207a048c38887130b9e1c1473485cb163e2c6c0728ed91e0a1cc4132815f05a200a4013835712950aa681e85cb0e2639a438887870e0a007c09185cf1cde13b40728ed90e62099471a844b02be0b441ab84090c3d099610e84e2828f0fa412e89db028e13b42108265120e308c60e80e50bf613845e0845702322d7c2028d2f1c6a1e9c38587870096155c22642659b3a367c6138a89125e1944046806f18ee0aa466186990fb20bb40e38265197e209a210c25d0842241c61180e521221e4c382871709ee2f42210cd9f184e039484886510f26330c38287168553309c6de8030828f0e9400f84ed207a048c38687110e263c6c7378db70e0a1e1c73487910fda03947828ed90e623e6c71a815f0052009c1ab82d10786101c85f86cd0552155c225862508421e7439387611a7a051a154cb1f16360aa2270c14d118a437c7d887e887af128c27680450a0e2ffc4978651011a3ce40fa82251942359c68b84e902d603dc62d84e108ae28d417683d71faa1e8a283c4ed207a39bc0918a071c69128e12884a30a0e00e43f49143027e145c29485350b9613b42398bbd15ae3fe229ac14d0b963062294c2510fd204fc01c914304ba0fbc23983db1f361e3c3cc87851d56181420c83bb0a52172c56b8ed48a530f6c8a18f9b0f22399c8678aa90b961e5c5f74507894609441f780770a2e141c328808d0db20efc463839d1c063a842b785ac8a4703940af851b8e561cb438e8705191a03ea283c04509e3172c5fd44e9822604948128be68947094403b89db0a0e00e43f49143027e145c61084ed09462f3c2748c1b0af605345df80e508ae04640af872b0e3a175407e8c2905da13c2274c0770072450c1288c2109462f3c3f4813f04ba42443cc8eab1daa286c09284e9177d128e3f4813f038e128c60d814d177e04641d644a3a122128c3c9451784a240f43898e690e221c1400f84ed0246142a283c3ef00ee13b402285071aba145c5fe892f0ca202348a18a8903ea089464f802518b200c40108cf70e023c1228bc251003e40f4091850f8e221c4c3828e690a17039478290a502bd141e03b804507b6141c3289143193e009401090448a0f0f6c022807720862ff2270c4e118b5135e1ca84d689ab0f6c26a8e26892b192424a8df3074513de111902089e33a2401844e98f2e00c218ec4e7063913961ed8ab486d308741b444ab8956394a271c369078638aa270c6a71a2d13760258f310a563c8a26cc4570ac6299c0ff86f9078e1d6a26bc561014513067cd90450a6e1e42255c2ed0cc9129e0ff8af71f8a0c2c8fd44a38e0a1daa221c7991d561e4438e8e67023246bc868815f080a47da0d3c02d034e110c02c445b87da00b404590091d5e3c9c12b8ebb1e1e06b4052441588d626da120c56704810fee00e83b98bf205da06ec0dd1a010ec62e785c919cd0e7e2ec8ed086e316fc66d43338b8e17646b1431785763ca20eec6fb074505ee2e08d1081df171c2ec8c22817f16fc67840bb8e9e098a02dc17b009e08ac4ed80bb19d2011c05f804500b6337205fcce909c60f6c6798451017e2dac0728f9b0f221e4c3cc8e670e0a3aac50d8c431a021c5c64288f1001a0494561847e817f02fc4cd8cdc817f0114674404782f6013c05d8ce907b62f840228cdd008e02fc5b58093003e20246219045004a0fa4041812d103d02fe674804511d63372023c04f017633a45f0817b07b633cc023904316d5011e05d804f17c233cc0918ce9008a33740bd84e307b6276c27d8d310832) (q (ReplayFast.packedGroup 6 0x32140e3887481573f0472f8417062a412200dc0dd085201ac12e89db0fd23e5c02382430072450489282530fb2112c03b83e908e60aac1d780ab026a0a6400d906312ca449c05c83a30c2a02da05cc44b00ee11cc20b80b7a00e1a1c25e86ec803702e4060801b0732105c8248ea30a2502ae276807708e6003411a8073092a02ac0f4838f05c238da055c0b701561de41d140dd80d601dc02d86b701e60372023c4ed00d601dc1f4803904ba11cc4ed80930d321f6436c823f027e011c92e88db048e112c14c825703620fcc00f8d33078642fc32b82650776169408f822b0a0205d208fc44b070a047c37542658606128466084c3108221a41498175109e0e14115425788e61e4478d82571a66369a12bc4431765011e276807708e613ec023878f0f0a095c20c83bb0b4a05d402d425789aa2f741548cfa848f00344a681b1003e369c35c870d048e139c1324247a462310a0d8d1bd17c105d635b830f0c7a0c4a023d147008d01ae03583d8823f1f6434c83e9007212c4660846280d7095c0d884ed07d2097423989db14be112c5af83eb001a1d8c20283d3089e049423f87a90f2a01ac7c6828703c214041f983dd0b0e340c36f811e80d70fa42fd825d16be41242258039015a00740ba907d00d6091a143cf8d121607841f988d107ba154c68142578362024c1ec87d907d200e412e89db07d612fc91183ba83630f6423981b113b60fa401c825d03670a1c1f480390fd211b40aa82bb06fe1f3c216801d081e3cc428841b187b20424198412f9ff60fa401c825d04ae0abc0d981b0821304bc0948108866300e41f48093096e28e401c8e2f035a095a173c345245507960f28eba850f3fec14383d51382419c94683ba850f15b42b583c120920eec79887cf202200720d8c3bb0f9e06c20dac07701e7173c02d404799f6173c02340cd819a03cc02281b500ee2e242e58b86823b047422b83c6836b2e2c02285bf170d03ce066803901e624bc3288907228608940a282871e6606d2143cbaf07ba0d420a2c08d00de1f6401c91430ca20d1a079c0cd01e6051401c82511b5e01dc12e847313b60a1c225815109ce051c19885cb0b9e2d1c5d684571b66181c1b4853d0a763a8c1fc88db1bca19ac31982e6866311cc94084e7089600e41288daf027e01dc12e8b4917520cc439581630baa0ddc5d88db30c0e14f429d85711d46236c824863307463f0470382e686633c6c38e91e120750a1e0a28251028e0a1c19885cb17450cc62cd8d94850f00e46d7813f00ee2e945a4859b2076000c843871f091d051601c82511b5e05340a4807707d209747178147028a04ac3cb818d92063c941dd414588e6063437e8451028a2e920c6c4ed031a0da41fc418d974a00c42cd8642828f01dc1ab40f3819a06344ed80f307d209742398147166e2d2c940845709da0cc4143844b07d60624113876322b22d7432b847c866311cc4ed84e3050f2ebc0dac5cb1755051e079814704ba0fa417a8f32828f03cc23984e31e6503ce07984e708e63c841f4825d028e2cdc5a58b7d08ae0da45d78b5f080a463c85a414789ce11cc79083e904ba0f740a380971692115c1e8414787ba0fac5af844f080a11fc3d185bf028d03ce0798b4b16fa0a1c5d340f3a30613b42398f21027a03cc2dc83dd23060f42079c3dd08e613ec07987fd036a0fcc3f4879104ce1d7a0c6c9db019a06341f4803904ba11cc09582f70f2e38bc86f89030eda0eec79284fb094e11e416c82bd04d244bc19882db07321ad44b080cb1e5a2eb20c6c4a308e62cdc4ca8039013a38bc0b4818d24ba05344628ecd05d211347d78bae831b2df423984850319128e01c8473013a38bc251925d029a2314766844d1a8612e2251c4731e66121601c8e2f013a0fa412e893702120eec1fe9167089a05240a59153085a05c42078340889b0fa412e87e9049a099c0b282ff1f061d021fec3e90072097427b850687a311cc59a803116920f441e3c563040a0bb41e3881287f32a5c0184145843a172c0a28ba286af2cd42e58b32831b2cdc5d7818d174d0d460188b4909b22d6a18dcd092172149c7bd42a183120a84295844c83ab089c33d831b06a1004e7f7801303e5051e5bc8e4f168d03360a3859106ae00e4066892f0ca2023448382250fb201bc0ea834795120404274801c83ab16e41ee80310b7e31cc26c805c81e71f641f4803909c103360a3835713b607542dc8357019a437c4ed83e904ba0f7417a904307ba2efc7cd87910ac603cc55542f5844e05ce53283ea819b16e44ed835707ba1644242847309f613cc1f4803909c60bd4066813f02e60eec1f989370f22007478d871d012a40f48688bbe82e703543e78155085a007415d88190bf20fe456f8176819b11cc27984fb09c60bd41f4803904ba1fa4125824d04d6099c06683bb20ce0fcc49b85f30f2200741808f1b1cce026c1638299068e0d2408986571b4e37f460d40cd8fd2092c23984e307d200e43e7801d019a3d8c21681730bea0ff472c40cd819a00e43e7801d0fd2092c1f4826908e61bdc2888adf073244b217ac3e9007209743cb812b1c5e129c89784a30fd209a479582f505620b04481826b202229a42f3863b1e5a25840658da089c70fa401c825d0312138c28b846d02aa0aec288801d0f9e0dfa28bc3e9007209743f4824b0a22) (ReplayFast.packedGroup 6 0x1c34389857d174636dc734832b01fa058c1858b78818b01742798a5281570fa422f83d51f76099a037c9db0062003401d80ab018a0a4c03740c588260f94037825d16bd02ae2e58097175501be7998bae807700ec03b8b9d0b962e6a01dc0c5173d00c60068031007602ac0378077008a0b4c6aa406fa06201146de8d0f2286023434b8651004a01bc884813f1932044c62a8021199e3c1a055c03b21e200c2052c2430133112c055403b8062003401d808d01321d7448385dd1aa90266046875d046100ee018800d011a1d74046806f02261f644838651027e04c4659830f1b2100c601d8251014a011403b800d0132042c6aa80dd02420454018833518b10376279801f01b9042e12880450216099418683db09363542085c01f04ca05342358daf002e00940858f0502263f6a132c2d3008a007c23d84f301bb143c6d3409993b6003401d80a504a201dc3f4813f01ba026413283db1b160c4c090811500620cd4638426580ee09443f4809909e6097400f8e2b07e607d43c88f1b1b4e0a1c24d812104ca00c2143c11324ca258c12e8039082610bc7c982d9063e0d9c04f89df0ce20d3204cc13f04ba01dc0a6829b07860a1c04c831381ca13cc20f4287803e49941438c6a8537097403b8313003e13cc14d8e2a8627499421940dd807609443f4813f13b6003405280dd06260c341e183db0b96007c279849b18de0454291430d803e0c32189c5cb09e6007c2728d8881bb03742e58251003e205438887130e0a39a43f4814d04ba007c279850b065627da186c2092571037612887e9029a04fc00f80dd0786172c56b8c69050f13cc29140dd8b962b5c21940a5807600341868077014a01142788bfc814b09444ed80a5050e1fa412e803907de104c6d2849b062601dc60d849b177e11646d284131842037409f825d00720fbc5e780210a46044c4b182d9085e17544ef88591b460d9c6148e0710890a1e4ed80a504a20a1a189cdc30a4a21643e780d5054700747e78155103242ba143c3ef007209743f485cb082604fc1438c1901ca42443cc8eab02be044c7c982d9116a02744ef8859103227dc15180c0814b09443f4813f04ba01dc0a68243014a308403b844b065602ac4b18bcf061f071c1d640a5848609443f4825d007241742b784ef08be01dc6d2844b065602ac2978e07050a183c24e896914fe29a405285cb17de3094072865b11610c3603b85311821096e86b877e848f36ec533403b801a00ec169824684af44cc20e8992848f01146ab85bf1aa508c602285b91aad00ee00689db046200ec12b824704b60a4e7a4829284b70c3427983f30f223c6c6d3811307d200e42098da505b2096c1dd8ddf0fd1096e20982d91f26096c1dd430d87ba4892123c9db048e3d2412b8292855310442058fbb1ed214847a1429384ba0fa401c84131b4a147c29385211ed2027c00e83fd06810a1e26d8c1884af09741f4845f07aa0a4c14382a909e6007c12e915b0656095c63b803124fe0f0c55d8e810a450aa61ee825787d2117c1ea825d22b6112c2098da506564b0c93f82571b4e1344714429b840a0cac018429387d2117c1ea825d048e0a1e7dd8b5e84cf15ac22f825d07d200e434c87d907820eec21184b51ed219fc24b4247a542309a04cc32b12c500ee11889db048e00ec2dc82091c923c6c3c890910b96366a01dc25d07d20a1c01d813f08be112c2098fc104ae27fc26881130926369a01dc28707d2117c1ea825d00721f643f4824b049a09ac13383c100760eec16384231b860fa422f83d504ba456c209832b05363f0412b920f0c92193427c80990c6a041429f428787d2117c1ea857525863692142c45f096a125c7038da484b7369418b88b484af3f0432484968463276c098823104b6095c6c684f307e61e4478d8da709c6121462542658f2e347212dc25d07d200e4132857b04ae17ec12d42658462099465a8f551b25099621083dd003e4b3a12bc2571b2d096e1118f310a56203c142893717e1095e2df8d90848f16e451542358c5a0d4a118cc150b7e30420d8c58d22aa08c47bd4175893a114c118869c8253104c42340dd89b6306a066c36b02c9003600680cd01ba047e03b838116d50376066800d00372db42df8b68801b033400d800d016f011403b825b19b901ae70b8fc0801b033400d806b008a337c022800d18760f742738f9b0f22399c5b3400d87ba01148a0812919b211440068a5f21fe337463d855b00421302006c00d10aa0494502406b808a337c1ee84e7008a2f5c00f8a8508e63e6c71587911e36369c1978201041231ec0c48cdc808f046422b82070955006e066804700d6037412191b500ee0fa401c825d13b6112c8a080ab0556078400d8a7f13be0eec51190490bfe396c703861b023e054405c80b7026a0c041a58965018102de03b800d02ee08d40728073014a02da08fc03907d20eec4ef8a7f03c246d403b825d08e6276c3f485a502ee132400e850101361ba41638dad070a003411a80e5016f02dc33188b0803701ac4ed825d008e0374121844b015601dc15583af0036130c90080b980e22dfc11a401b81ba10a403589db04ba011c121844b0156078403b914108e61fa400d91251f2e140425684b31ad2401c2b78a77053e183c70386e91b5a0e14006823501ca02dc331889b11120c3444940b79a02))))) (q (q (q (ReplayFast.packedGroup 6 0x3457f43e7801a2bf21f2c00d15e90f760068ac687b7003453743d9801a29ca1e8c00d16590f1e0068bb8878b003460643c3801a2c1a1e0c00d16050ed60068aea875b00346be439f801a2e4a1cdc00d19510e5e0068d4a870b00346bb4381801a36121bfc00d19d10dc60068cea86c300346714357801a2a2a1a9c00d150d0d460068a8c869f0034601434b801a35ba1a3c00d15c50d160068d6c868300346b94335801a35aa199c00d18090cc60068d7a865f00345c74323801a35e218fc00d17290c760068d70862f00346c34313801a3392187c00d18c10c360068c62861700346324307801a30c2173c00d14b10aae0068c5e8553003462e42a7801a319a151c00d16810a6e0068c528527003461e428d801a339a143c00d17210a160068d74850700346c0426d801a2bb2133c00d15e509960068d4c84bf00346a34247801a2e0211ac00d192d08c60068d48841b00345fa41f7801a35120f5c00d19a907960068acc83b700346a741cd801a2e320dec00d172d06d60068b628367003450841a9801a32920a3c00d18f904ee0068cac826300345a9412d801a328a085c00d178d03ce0068caa81a7003453a40b7801a2f62055c00d180d01360068a3e808b11844f9403d87ca117c1ea4033847e3a1a006c0ab00ee003406980b701e602ac03b8d01001a02dc05580770baa016a006c00d009a02ac0858045077a00cc01e87cd046a10a48d5919c821702ac03b800d0ff2011605b804501e602ac03b863f19b903ce0558077016e042c079411f87ce386c01983bd060e1f32085c00d021602ac0268033077a1f342148235007a46ac163825f023e02dc006810b01560ef403b866d0b96279402e86070436416411f87150df2430208fc5d3001a042c4cd80b72379043e0de87f48217174c05b82a6821304e424640f987de05346d484c681df252453480c681bb03e439540c580d613fa055c045001a0314055807f01b9031602280ab001a01fc06240dd8666337a062c5c706e102ae0558217001902ae05580b7018a03748e08d0681bb02dc51380c5801a0ef401983e5076a108c02682350bf60fda05bc07f001902ae006807f143101ae35b805a8077132c264846700d5003601d85d3001901ae234806a8077003402280ab007619a2055c00d008a00ec03b833281370e6c824403b813600ec2bb800c813700ec03b800d0b8e17645d5403b809a09741f480b701de026c13680b701de00ec04dc0ab016e03bc01c80dd07d20974006804d04b22b8415580c501361e6a062c04d018903be055800d01a6097402680ef014a0372077c0b701560fa412e800d01de287a07ec6a50c0e16ac1e983af1d9503be5168243009a17641cf805d09da05ac072802103ee45040258c730e06046473387351d2e3b3a05bc0ab001a034c055800d009a096406e809301de02dc6e180fc816f0034055803904b2024c1f48083027e02dc2ec8c2115ae0c4a077c25908ee08dc516848681bb003450f80ab809a02ac06e810f001a096403b803907d2097408481b281bb02ac03b800d04b20374049820c81bb02ac03b800d01ba1764077805d051a366a055c03907d2097402685fb0156042c7988f8d015a0d3a085c3e904ba0134006810b0b8e01dc2ed85d913c2364c1548e4082170034516804d07d2097427380e500961c0c1f58e6707a6113c809836081570fa42fd8077001a013412c8a39015614ac79881e50072097417390488157003403b804d0156037408585d91b25042e0068259147208fc06e80770bb2308c18e805c8157003412c80aa81bb171c00640d384b2176c02740bf835232f205bc14d0fb1011e09b8283209900c62b08046803700e41f487d90766035433780d2801b00c4006811f0062006c006c03113b602dc05f800d01ba01145428a7901ba011463d8a8507de276c2798cdb077e07840e3839d16ee251206ec0dd13b609741f7803b04d9037603b82ab04ba00e41f789db01ba042c570809b8276104c6d2834305b227fc0548a7f13be19c45348859003a186c04d909910322594627410b80ee1e6a06ec07704ba276c062c45f064e13bc2b783a31c0e47f205fc0b7006202fc02280c519be011454285b9039a3372062d1c904ba07348ee40b78062003406e80b704ba0fbc03b89db02162f8400f80c51b8603f467d909109b60f6c3c88e2b1e361ae46d381130919031603b810b17c211dc72480c51e36076c67d410b93b6042c6e180fd0369042e03b80f3018b01dc06240fd84ba00e41f7905d14720c8c2d08bf081bb00c400680dd1e920f6206ec00d00620374022837119bd037606e825d07d200e44ed8e33082636941ec85270a4215fc34e8f69025a3d7421381ea81bb276c06280ab84ba024c05540c580720fa422f83d514720f041dd84131b4a142404982850fb100360068031017e33c403b8bde817f00c400680bf19e900ee888868880630034018803b05a601145c1406f848e151201dc06f001a00c4818803a80df00c400689db007601bc12887e9018a370c12e803907ce104c6d283970a4a1a7442c9007084e0ffc22582a2818b051c12887e900ee03145d48b5b0046104c4bf8b49022a018c78d8791212217545d28bb120ba25a42b78284818b276c12887e9027e09742e58da50a2a25fc02e80c5168e13cc82c821b07860f141ed87c7022a) (ReplayFast.packedGroup 6 0x334025809b01ce437c02740e78f5e0c0c2dd84d509d611341f283f9061a07ec2e2874908ae091438a870d0e2642d437c86770f52101c2048dc705e246540b78fd08097033404d80e7026a43fc0259141009d012e0258119061a16ec185404b80e607d42c081d9009616ec1cd830d07c20e5a025c0e509d616ec1cd81c10095039e04d80cd09d6024c07390df025613ec2fb881b02460fe41fe83d10666156c07282450d0603b441e820d103204ba073c093019a135407384eb038a0c7c22180e5003e40f410a84e10e2204fc38287d9018609920e2c1d909d6039400f903d0e221c4c3828e690186057c09f87d90b760e5a066c0cd06a223641b8809b14be02dc0918189028e008c0e28563040201a43868e6f042e0fb486f85fb0526214422b878d03d5085e1898217227207aa0e2c0b7024613ac0da809301ca40f438887130e0a39a4061858a81db024c28940cd8136297c2b380cd013613ac09181c5078210cc0c481fb01e6008c7c285150746101425c840101d907160e281891e82079413381fb1bae1d220e2c1fb0aee444a076c30b21be0c8a066c09b14be159c04d8a5f012612542758123045e101420780ed03f6033419f90b507820fcc191844f1ef60712076c22d03120b14159842901da03940fd8806845f0e741df803907d209742f8869916be1592066c1fb22261c4c3d487150df2048c24a8405081e0cfc85a91af0966113c23d83ed21be0f542108f7a8137033404d80de819b026c06641a789e6110a073c3f90b760ff204dc09b01ce02dc1b8807b034e022c22d8de322120c4c0a384710525069e073809b016e0d4446c8371036a069c0f58241045e051a120c07b004200ac78290230e060c4c6e7914114ce0a4a0d3c1b501ca01ec09284eb06a223640d3822f845e40820d3c1b506e201ec0a3800d03fe012e304804b027e1c0c3f48dcf2561039e03d837909d6026c073856701162a8422d8f2709f6069c427417b8b820ff2073c07b01ce0c7c88080e50e5a1c1478f843281cf026c073817b0b820a1a0bdc0e500f6440439687051e3e1cac6e784b51f1a08bc26e40e780f60f4488080e50e5a1c1478f80aa8137026c06680df86e20cf41bf40cd82f6160204dc07b0242162404d81b5005a0dc406681eb072a0a3410287c500ce0a4c38692b51fde08fc2c18312819b0d4446c83e910a217ec10b409b80f60484108806100ce1c5438986f91cd2136c2b4802d09d61fbc09f809b1c5e05a46e3843301be0fb445080cd0829037e132846109d6084403387131cd20de40b380e701be1c543b3827f0e1a1ddc3a883f106460cfc89c841d080e102412083a70a9a098a04dc56900f6048410880670e2a1be426d802d0e2639a427587ef027e0de471c870d0b1a0fb445085fb047e48a404d92310615026e2e084b504ce026c798458d80c204f4275807b0242019c3898e6902ce13ec24688fd01fe346c21c8431121115a626d807b0242084403387150df21c342c4831f048e0e542b48ae51fde0a8c17488c5065d136e03d81210422019c3898e690b1a00e410880670e2639a427587ef027e1fa411f83bd09b51636030809309d61f6409f87ee8b13018401f801f0126018c38887130e0a39a42c484eb018603942c5c9eb03d5162600f80630e2639a488043e188ae0e541f0888e8b0f06d40ec831e8b03289422145778e2a1be42e084b48acf159c1fe44d989b20c722b6c00b1c4515a6122909500062aea2b3c5c10155159625b812e89b313641b044ad895a0a8a196c12106590ec602d85450761055e37081571a6d155e9078dff07a912b625683068aab173402e45518b9a0a1a256c2a9061e198c25645478cb6198c1a045458ba2016a2a0c5c9015514fe0b582031cd5119623283d48a772ed43d64537824613820e1c1c3104514d601180688a6308c40e182348a5320cc41c8ad31075148e2e683448a2f03ac17280588a2713ec406851189be13ac19a450f86f23aca285c443064603cc03d82cd0615141e28c84f784062302279c031061513c62b8856f144513b62e483c489d3264413889d289cf155c4d544e58e061cd495544e3838e1822270ce0b00cd1156275845489b7048c1bc821122261c5438987511cd2209226cc5c1068905ee2c8817a89ab046409183c6899703942758aa2899313d42758340898f0484705849288ab049c33184550fed13063cb919f058a0acc07644bf84fa081c37f87aa897b0e5c018829a897342f475844b58faa0172259c7d50351013e6df804e895b146401081c70e750cf62da828c8483159412041a7867a069a0eac38703a9116e7e3845a81470e54051431986322372150c22d054111d61ef8ef28237046c23a404f84b2013a074c4a101d1129e2f584a6856f0abc15b441188223242145c3df1301029e14580a6803317bc00c44ab957601ea253c5e30bd2179456044a39c221ab43278496892b149c53b40458d2a0112249c21d00d1123e2e6839a83b316ec1cf400d801a0762246c00d22dd121e006862e890b003448d447d801a200223dc00d0e8911ce00688c288db00343dd4467801a296a231c00d14ad11860068b00889b003457c4443801a360a219c00d1afd10b60068af0885300345094421801a297220fc00d15f50ffe0068ae680f7003403d43fd801a302a1fcc00d18110fde0068aca87e7)) (q (ReplayFast.packedGroup 6 0xe7c0d383d1033643c40b7401383ea084c039801300e1069e0038077073e08240e68085000e066c03b839f065e134c22881a7027e13ec09184e100ce42d421c870d0e261e1473487a90952058c24086590d260ddc32b86eb0379069e03b839f0fd209440b7419b80ee0e7c1978451048e0e541ef88ab0e1a066c6ca83d08337091c19784d307be01dc1cf839508a2403c3d88475027e1a5c0b7c545036901a6034810f87be107426984510e1a1c4c3c291390f5211d4252855d0abe3ac432c848106be043c3204085810a001a0b6c6d902d902160e6819b034e07040e286d9010a05b61288db321ce2dbc303408589d61b6480090df0546115c1e8881d00ee0e7c21481b3114e06d410a907b01fe1c543868405080e102437c8085047e3e5c1648677200a003c0b6816f1c320504177408587da021c042813f11b6005c2708299205107160e083d10126437c40e86a500ee0e7c21488a704a208246d986070a1a13ac2b884f1209214541ce88950cae0efc5f480991cb507061e886a500ee0e7c1f68429114e01ec3318127043a15840e080670e2a38c42be851509e216bc1288092838301dc1cf83d100f6087433183ed09d600c40e082a3036a05343f541c180f6096411c83790a51069e0e68077073e450415184eb006201ec6de85510369066e0de8077073e1724143418980ee001a0b9c5f508d205a415c84c482d311a420d414586920bac1a6406d8eb21a8c333404b84120dfa019c55d0abe14e2009cd2500f5001e0258007063a00cc009814500260aa40468699047e0c742b1807f039a01b403d8f3905da0d2c10381ef0e861cdc328812d0a0e0d12009c31d002600ce02181f680270fa401c834f00fe07341ff831d0026039404b834b1c5e24dc1dd803300f6089c09590df031211e416c84fb0a2204b405a8201110900ce03f81cd04b2276c1818121040a00cc736813f029a1c4c330833480270d3c03f81cd07fe0c741548097022a0d2c1a2801300f60624096812f838e3b643818f1b119d004e18e809706960aa41a7811507d201fc0e68303027a155c10282ed1cda237c38a82230df2299c09640078096004c003411d8886010c1cb40138026241c0469109011a01b403d84eb097a010c0d34013811a01b403d8145024a13ac04687d9027e241c03f8651002600c4256401388860c341cd845705da3a6c53340078096001c04e801301be007c81e87110e0a030c1328097072d02761fc809707f9004e02583e90072001c2758123008a40f426580e50e2a1c4c1bb86f91cd2057c09f846f0fd209a411f8013013a110c10491ed1c5d0276717856302d207b40f9820505d241cc03d4013808a40f438987a90e2a1be4009807b023a110c18591950ac2472c32b809d01e5047604b830d232a158c32b809d10c20e6a04ec19b11ee1782009c045003e048c04e809700260c2a04ecabb0619011603f839f012e0c7a009c4931bb228d2003c00701da037c091801f207a1c4438280c303ca1c4c3d484eb04b2276c03f8495202a101420784b908fe3dec0f380cc800f0fa4009800707fa13ac08e84fb0666027409582f7025e1f040ea83c5090e27bc022412fa4be03a41e98d090789027603d812500fe0f4407283fd07d200e412c89db06660f8c717893707761064019813f08b900ce01c8e2f013a097423787e9204209341258a6905fd001e12e801300fe04bc2758123000e089c09590df09f6239410081890261001e12e83e904b2276c03d800708d60faa003c07f024613ac18f83e9007213ec197845107c6158c1028e2f126e05a41dd8419006604fc74c8e27000e1ee2019c46f0fd21ffc019412f8026027412e83e904b2276c00f84eb0246039481e87131cd2057c09f846f0fd209340b9925f025e0bfa0b9c44f15ba4632097c09d092a14840b2923e823b00e48b1812e81db0ff4021820c81bf01fc0e0401384b2276c03f801307da03b41fe804d07a213ac26a80e5008608341f58b5f0896047406f831b090e27bc48780b31175037e06f83c6823b09644ed84b1023903b603f80ed02e6070618f8043048d05ce275801f207a1c4438987050f52030c5b3829a81db004c1f6825913b601fc12e80ed063e0a8c22b817316be06242028131040203fa0b9c07f0546048c1f6807b027a121403782050262088c2ab88de81db097400983ed04b2276c17a80ec825f09741f6825913b605ca076c25d0246004c1f6825913b601ec09e80ed09a2039410284e1027e0fac08ec46f14c903b603d812309d6039410284e111ca04fc237401380fe13ec00983fd009a0f441e3833309d613540728143008608341f480ab01be0624271810a81bf01ec09e85572161004e03f812300260c7c151832f0286010c1f1824707d2158c08e8e4b00f61c341508131004640ea009c013019a23bc06f829a819b0c8c021825e8027048c066801f20761c4c7348013027e039e2758ed28027007c81d87150df20fa43f4823f00260c8c15088610351004e00f903b0e2639a438a86f90e1a12342ba84d3097203a485f84090996286c179830b0ac6004a06fd03d1c12286a066c07b08e604f400f903b0e2a1c3438986f91b6e39a410280cd027e046c76a82aa819b11bc3f488e5047e134c55d82aa813708140ff810a8097012c26c404f842239b2025c04b019a037a025c0cd0b02) (ReplayFast.packedGroup 6 0xee1f7919713d201e401d85ab04a60d62036c0511e6201fc036801100b501b6001850100d201448cb802d235627a4036857107463f0404f80a680f315bc1e9859f035e0344262406da32e014403483a30a5a149419d406b8d6e09dc02d40698006001a028c39d0006001c028802f005a0ef403582a5029a01a2035c07f0006014400380771d8611dc11b83bd0102014c03582af00da0c944e780ca80db18ec30783a280d70204029805100f201fc001802f000e01dc7618477046e0ef41f7806d232e00b403587d301960b6c05e90af0182027c09e80c90c4e18ec163860d06ce0db41a440c9800e01dc03f8ec3046e0ef48cb802d05660ab4034830105c20514894860d1d46181a040c07f000600bc00380771d8611dc11b83bd07de465c01686d9096e01ac04080c9058e03ac065c0cb1106263422289848197032c440843f1311032e21c8437110d032603f82b306a2099c06981df038502063138517058d01b6028802f000601fc1ba800700ee0e741de80690976130c3528ebf000e01dc03f823708ee13244c58987087210dc442894f131d01a600380770b2201fc27d843102aa3b1411b8477000301b403f800107b60f640a3812d046a06a40858123021e1d22000c56100fe000404085cd06c20d4c1ab81eb062601a405b4081868a10b4136823101560a14034c12300d100060008023069e0834145833280db0e5c1c285110f150146001800700a20e8a035c0d107f6398a028cf4500fe01dc11b8477005a36bc12983ef0106000c534801d073a0ef402980d100ee01fc02883ef1f5a0f4c3708277095e3774192405180aa016a017c05100d6054416083a314d200ba028c00309f601ac003811f01ae014404088ac80a30fbc064806d00a2032a06bc2c101ae0ee421540cb858a0b0415e82b1232e03bc1d0406b8006001c0359197058a040c1d180a18486397a040c2db21b901b602980c880d73cc41588003232e01fc76483a30a5a13ec31d806d07a601ac1f7815680db0fbc16282bd056201fc01683d51d46028420180d51b5e169c02d86b70722032a001c003246a000c15883a3005a0ea486e40039d920e8c8cb807f005a000c15f815900da020435b805b0cf2431a040cec90746000c15d8e03005a020412a8da30b5502061ce89ef00da3b2401683a30006056421884a3115a014c04084b70252032c4be81db054e0cc40898a7a80db00b41d18ec90006056403684fe82b30aec1f691ab08be0dcc0a983d5099e14240688e63003a17d45348f310ae501b627c806d00061adc15f919700fe0752036c0031d9201fc0ac816909f210c402d817106ee0afc8cb83a30a42149c34e82ad0c763d740364171855a0e8c0b484f902b201fc01681710642016c293863b232e148415d8f3103be19e47648e0302ee02041b2808b011208cc89f417789f2061c1c9853103d505c60b484f902b20e8c156807f06ce0dd402d86790a4e0b8a0b4c15902d1000e03f8055005a05a40018171032605520b8cec90746465c1f6845f09f239040b983d5092e391428486750a5e17fc04f802d014f00747e78171014d000e0b48ec90746000c1f6845f0eea13e4720817303ae0f52001c003030a3b2403f81eb046201dc2e0826480073b242188169000605dc03d807f005a0de4189877303260a4a0bbc39d1d920e8c8cb807f005a05dc0c280770cf214842938f59030e345473f86e507160b7434e8059093a022c08981c5039a10740e08312839b25542a5854d12ad0716798807708660a3402e8f3d0155061e03d86290d3a12740e2841d138a061c36d8df5139624e42ca854d0865061e4e486e91e5626bc0c38311016226820e2c313050a07062e08322830f271c44e84451379061603f805a82ef01fc0c2817709be0a140c3860f0c760abc70184350a660c8c03b805a830f22b402981c4830b39fc94b838a82ef26fc4e184370872274486d889e82d301fc1158283150601dc2e08316800701fc001815902d20534728805a82d3000c0ac816907463b248cb815507da117c1ea850902ee273c0c383c31eba19c20bbc00302aa117c8e641698cfa3144593815482b301fc02ac6b7084a01dc00883ad0ba20a32001c3a31d9200b400183ed08be22841ea8509001e0344731801d035a10340bb40118bae17241bf400f87da117c1ea9053099e13e42d181690d5d000e1ce8ec9005a10c4001800f115a014c041813912f9003e24f89ee80073b2421881cd1d920e7403f84ff0cfa3144045815900aa014c35b84d1074614548cb81c103b2016c79881e70286058c39587290e3a1e147e48aad001e000c0048011046a14c40c241e7876a147a0ecc42100fe13fc35b919703ab147c02d41c180fe13fc33e8c510d6e0e741d191970226114c0ea84210381075603f84ff0cfa044c229839d01161adc1d19197022a01340e0c57f00b5056603f80b7052604540e04055873a014c02a82db213101560ea805502b2248c222891e80ab0154029826110f5075602a805303aa0764130887883b310fc0ac892083ab10e421b826110fd073627f867d005a020c09c8452838b212c42984371099070603f8293062629ec0f541b3887a01ea0d3c70d1b6e489c00787131cd21c5439c80231b4a14541478d0483370c2c021829a81cf40f43898e6901cd05be04b8322810b0734042800700ee))) (q (q (ReplayFast.packedGroup 6 0x82472487110e0a1d1c1188027046902d61fc834b072e3dac81e4095812a02ce10680ab0a7e042a04ace3d1e3a4902044c6a11979021e15d87cb012a093a041c0230086395c1e0406d8046010c1e04051829a021c128806c800b049410e8b0b0aa6290a001c0af07da11ac0a68e47051201440028003011202cc04984910f3e04cc04140b3a34e043419c910e811305341f6860b235a0222028d141016601dc0578050816711ac07c8077015e0534030860b04aa01140598093200212443ec879f1cc60efc2fa8835066e3ad2059c03f000102be03f915b015e00e41df915b015e00d401c846b000e03e470b839c815f160c1288006815b0b7c05e40a7838e063a014c1250a1d009e28c821b003e41646da856d0e21002e104801f1e0a3b640058029004e072c837901b03d90286306863a8133048c07340958ade150a045c14d13521f8c20a40858c923752041c16502960dac043408182263b3426a407d817e0b1a03cc5f9013e43d2037cdef05fa1a3a022c04500f101b6248836f135101ae0a99188805f01dc003813700ee001c0398f27005e0e8c1ce85210a4e16141df80390be205d2017c077005d01a61f4825d022100767fd807d076625bc08081ad0039019e0da83131d1e07aa02fd12519c20c02025d1af0e7e286a016c0d922fd0016208856f08c90006002807f000201ec016804b00ee1ebc028c051016d012e0178002805b001403f8003005a104c0038077008b07ec025402d805a00140018413000e01dc0028003082613ac02f834a805b0014001802d005f104c003402d800a000c03f800100f601dc209804521be00b4017836080bf000c209807f0a460d82016c003082e00b471c840f080a104c02f8ea307de3e0485b405f87fe108422b90b680ab0b0c94d4045800a01fc02a807703090016000807b010a229c2148005073e017c1e683d1008a08241f78067065e137c20983c902120a8c09881a720b1019e000807b010a10a4453806706560efa033ce330109017e0da805f037a00142e8839e80bf0014042800100f619f409c8413093e065c062405783c2003443b40058852229c04280010a3e01ea000c005010a126c0028085114e10a4000813100ae0fbc6e180590746149434e83d500be06d453c8067065e140c15140678ae2026202fc0050852229c04280010262015c53c800500ae01dc1cf80010262021432883d10412048412887e9027e019c38a870d0df236dc08d849b054501666f383ef1b86102c2088399062a29e202bc001000a04c404280570ca23d240224057800a021400081311e92161c002c00308260012011c25d03c900160008005025a01fc0a38003080a008c08587490e261ea400384eb00ee09f41cd4023811601fc0c480b8800b00b40018417081e00140458f2700e202b4059818a800b0624002802300a302ac023c5cd07f1008e03f8189000a008c0038047005f00bc1a240478006101488987130f521bd41f7802d1c72000c202841f17ca03fa002c003080a00b403f8361016e0dfc27584550062001414984bf047e160c1d84023840a07e405b400180460214023800700ee01fc0bc8ec300a2001c03b807f06063b0c11e8003023e44c427d85910001011e003807700fe05e475f8007008e1404352807707de00b403f800302f20c0c029823d00ae016430b8def088e15c446285a9027a240c44680af0039016603b817900fe0c0c11e805100a600b48d58003082e016409e831911c202d48918f7f015e0de4473805f146232e414683990a9101660168e2f118a160c75a85f32021015e01691ab07de01fc1818d1b071639fc37182d505ba28c470b8165039e0e3409e4047800e00b48d5807707de01fc0018303008e0e3c1c58e7f0d4a0b5416e89a900b228c423e808b02e608e409e8def06c6073a023c00700ee465c03f800302f20c0c02b868d0c2e37bc34f84470bda26a4048847d00a208f409e810711c2011c446405780ee01fc0018179060601a475f830308fa05e4028823d027a015a034c76f1189015e18c88e111ca011e05a815b10dd008e01184130005008e023839f02d6008c1e881211f5e0ba47f084848047011c011830302f21e6a011c047073e08640b5856107920a8c242811703e21be438a802320620f42011c0230fed011e1e48077063e10a445382a3022e015c0da820b23421f5419786f907da117c38a83d5008e14d41e8405780ee037c1f482a3060612142ab81ff00ae0f44114808d1061015e03b806f063d014e0908125069d0146100820b016d00ee12883ef20d6021c3ef8035029630e200cc3e9044617ec12d4003805a0144001808b1e4e0e8c0388191032a4072001c051074614540018019068a02ac03f81231e620a341d6821500ce1c5471885d10506099c03491970a8a3b24035856107a615f41ce866309d601ec379805280330144798800300fe00641b0802f8b9a0d2a00ccec900d20fbc0288f31005e465c03f802d00da1adc02d91ab0d4a00ec4f3806b14a232ec0e88018807701a403680511e6201fc35b805b0d4a00b48d5839d1d9200bc1e98571074600ec2688ec100a700b403491ab07de01447988003232e014c56f809501a2027c7d680a1027e107c026842104123862029c3ef005a036c02980570db2020c7f9813f083e013410484d509c101e605b81fd07f1) (ReplayFast.packedGroup 6 0x884026c6d9006e00d41638a811bda09ea019c08d000a006e6f0801a802f005c019403b800a066a019c08d0eba001a018c507061d005e04683ed056e020c12c89db04a20884018807b02da001403f8001229e07d400b838108da04ec141816b0302141a00bc08d07da0adc041825913b601ac80082c704a208840189143002e05b4878869700fe0f3c1f68ab700de231c70180a90b5a44dc751860f053e105c05682ca8063023403f8225229d0066007825913b6001403f8001009a0f1c1fc8019041a03b42b0803314f20d3c22b84eb014600c4199807b015613b41288db30c0e3a240d584f0806700640768001041a003c1fc8005078e09644ed810b040605ac01080e500560e5481180c306661c0c3838dcf002a39a483782ed01ea03c403d815f09d613d41a784890789006600c83c5001e15041fc401980fe0004072800f013a09443f4813f07f200e41f48005078e013412c89db010e006419986a502a236cc303805f015614f41e980a71bca15ec744847300f60bb4667872b02be134476580fd0dda418c44b4019801e02741f4804d04b2276c250801909f62ddc002800f013a09443f484a1006e006427d8087009a09644ed80010066027c1d18e5f014e02aa01bc2b11f9500ce03f800f013a09443f4800512da009e01c8da51f2604e414880bc803301fc007809d04a21fa400284a112da137c00080e5027e0fe41e3804d04b2276c01380cf00320d3c04c8119009618242028adf0065009e12887e9000a055454082ad06ea1bac05086ec80330fa415880d51a42104445680a10c7622f430785791171003e12c802f009a276c00783c5003206240db8326803300bc03b8007066600141e3804d07fa3d2408584710365003e0178027001e04fc03b8259005e03b400283c7009a276c0008007064e039427a843d1f7611cc03d869105da0dec00c816101360372019c1c70215003e35b807704b200bc07683e9009a276c3f487d908de09341358027000e0c9c00785fb0ad6108c357877f1bba0222013c6b7006d001603f83c9031200cc07b8027000a13440458d8e800b03dc019807b004e0004028809700760d041418317078a0da4002825108a2076c56283308077009c01980f7007601443468541006601ec000802701ee0dec2a38053003e087424987150e261d9c734832d02c60ba409f841509fa13a2028c03300f603dc029802700020fe41c0834b003e01f403184510e2a0e143b38080807700cc013868d00f6014401d8381069619747d94051804e13446c783ed00a100ee0138501004e00cc03d8547065100ce63c8033004e0f14055803b00ee17241fc403b80760f340034037866613fc0744033816a00cc0578251004e01fc86f84fd1b1e015401b80b100ea2c72058c12b21be0fbc92f912f07a61ac42d98e03118d015601390df05ee02bc15282f9006609441f7825913b601fc1df84c11c5e015444c854f0b6500ce057812b04b2276c12883ef04ba00cc01c858300fe13040c68e2e815f018401dc0af012a00ea057c007015e009c22040958b6e110c2de83ac81130214082403b804e00ec18b40818102053403d841506f6081432e920280fb007c0938b5906ba0e0201dc0970701009e05a800704a2021c01d802700f602bc288809504b2276c6d883ef006601dc27d807f000202cc2668ded017209bc1398089055e02c403e40898066022416b82e501c637bc0d0868e817302d40038095007602bc05c40b3816a001c01d8095004e01dc057851100f608ec1288db100ee0fbc12c89db000209d41c18389197a02c609f8099013602ca043c3ef0f6d00ee013807b015e02d4288809504b2276c00382511b620fbc019807709f6000401d80390fd2495c152813f0d42379493e8db90132021c16d863303d21a3c32285710b5d021e1288275059205e42c8800104b21bbc376869f1bde1aac3478961128e180414e83af116606fc27382950ea61d2c043824906b60d544d8408783a6266201dc0b5000e09446d8825913b600ec01380af0a220fbc01984fb086201ec1288db10b2209644ed807f010e0efc93e8997128a277431280b1071236b4138843b05b618ec30781a28163069400082591b7226ec4da835505a20a0418483050e9a24144d380e101622292013c25913b602d400382511b620fbc0198387017e1fa4013924d010e49f2013c0b5000e094405f8daf006e1fa404a80af004d02fe00080b5012a04fc04c814b000e02bc288825913b609446d883ef006601dc05f9251037249f405980a7041203943048123069502fe00081f5043e02ca05cd0e70db2009a04cc345013202aa059c0b3014f0fe4085850701ca029a059c01f00ca1c4438280e51db214dc0e3812c812b09644ed80b5000e09446d883ef006602bc27d807f011a450c87886970db202547f6814b0166022205ac07f079102ce26682e5115100b601683ac812b00dc03a925880670ac415e8149197900b604b8432804f021c128807707de020c12c89db000202241c4809503ea02d405985910002009c724870d0e261ddc3d4802d035204b411a913900560f7c1d585591bb500b63bb801f038e06ec1a2826d085a0a141188123005a451489c802b07be0eac836865f07ea00ca05ac3f9075a0e5c5bd839a812b094403b800104ea06e405a8027041a00ac04a40278002)) (q (ReplayFast.packedGroup 6 0x14541d184051f450056007813521fe000400a8345025a146427b87390e123b6a00ac013001e04d487f800d00e607d418180010b9a0174010816b01ca13ac76c87030e121c1c39a820f0f1217440bf8515059e067a009c0090046465c026400f80f6004c2f880010012008c003800f074629dc202840f200e113c00a801b0a46198c092853b090500560048023081e001c803844f080a00e403d80310066198c092848301ca13ac3d38787089210644ef904922ba090c014804b0059003e03d8015006200cc09284eb040e003c3928ee50051005628a807b0002005400dc34b033a0eb200ac001003a148a009c009001708c401285cd072d0026000805b0012005c005807b00be00c409280130052450442a802d080a0eda009c02f006600c403d8207001d002e02d8009002e00bc0198001005600fc1ca83a5026a320c039801903ea00840b580e500b2030c8a087030e0e00a46e780151cd241bc07a80f102be134427584f5006200f4209849e8013017c003800b006e0e94000803f077e0e742078405118e00bc02f801b0a4a004c072851104ae00242e683848037002c03d8379074a006a005c3a5000200fc01b88c70a2a00bc0158c83052e00340fa800b0aaa00842728a0a8017002c1cd401b800200fc006801b077e24d402980e500ad004e1d28037005e320c024807b094e0fbc02f8001007e053c121847d00c217fc20f83ff0842004c0074061868e0b9c3ed8504806f016c055817b0002016c05581c9007e00d41d286d9077e20ac07280371015017e7198001007e3f4a02dc001007e0e9416980070002007c0308cd100ee0112005c02100150136017804d000d00762758213024a198c88088910e550016002801c80af001402b4059800a019a008c0050021004e0028012808b00140224055800a0ec2029c0051d8d0146002805a801b0014006404d800a0242021c0051a6501060028d10807b0014115403b800a3c6201bc0051bd100d60028092806700141bf4031800a0d82016c005062500a60028292804f00141464025800a07aa00dc00503c100660028146802f001405b400f88ae006a005c82114150026072800904ae354c6b080291a2500266c48d9900520ad2002c00900ee001403683ed000e09644ed87bd00fe0f5c80a4005801201dc003800f04ba00e41f4800b04b2276c0028da508261254290869d1ed23d7403c8427055e0aec1258d34801f01fc1df800900ee38cc003400b801201dc003825913b601fc7808f3113fa14ac6e18223007201a424581b08013005c007802700c20064004816f000e0fb422f83d50ab2009c0078061012e11841f38001003e045403187110e0a1c5437c8259001600b2004c00f00fe009c1288001003e006408a80630e2639a438887050e2a1be403080970062008c00b825913b60394004825f07ee0f7401981f714f2417411a8559043605ac75c8faf05da01ec24481db09ea13840b3813f02820df46d78dc9004a06940204033801e01fc000801f022a018c38987a909d6281c813400980020394007802704a2007c00c811500c61c4c73480610fd204fc073815f02ba13441bb80090a22132404c80870d4a00d445782fb1d1204b2004c00f004e000400f8019022a018c3898e6901ca09443f4813f02be134438a8e310062008c12c89db001200cc01b8017004e0a1401a81a8806f117c82e84ef0ab20772019c0270412003a004c00f022a009c03f8001003e018c3898e6901ca05741bb815f09a2094438887050e1a36dc38a8e3104b2276c02c8dc307463c1476c8525001206e434e80fb079607740fa82748033009c0078061012e00040188023002e09644ed801f000a0aac185829b07da09443f4813f00321584104881509a213ac38a82a91c62117c27781dc806309644ed8027001e001403f8001074a00c4210803b218a023c1548a79060d00c6000800f003e00c200bc033002d00d60078f4b0001005e013800f00c2001400b829b07d200e404b84df061609446d7813f00330014000800f01ca009c00f84c700f6108412c89db0412205429b871505521ce40848018802f00d400b8026806b0014013800f00020f2c2318467003e096401b8591006a0c3a01bc005004e003c0308097061500d640a87150e221be4382800a806304547ee4027804e001c01a838508be00c401e825913b609741f4844b1b4a104c2848085092e13e404a8380806b00141868033801e0454000801f08b23b5c0a1851a804f001418680310072003c03f800104a236bc09f811501ce0d2c0198385006e25b422c8ed70e56104c38e8fcd004d00ce0078005061a00c408a83ad04b2276c12e8033014a0e6a019c001025e003a018c07f0002003c00f82590062276c20f83970056047408a90c51e0a0d2c3818a791e36233c1cd4031800a0c3200cc00500020c1c018830c802f135c000400f801e005c00c401b8cc6158417687230f921eb42be85970905005e0468005002e006c0468de10066005c041808d04b2276c0028043023a0c341cd83ef0d2e450c36c816b006e00d4163911503c607d4112855900f60bb43909208808700cc00b808d000a0134038822500f6142c0218050809b005c041808d04b2276c002807f04a21a5c026914280a30a6c16682348067005c041808d04b2276c002807f0066033412886972286) (q (ReplayFast.packedGroup 4 0x142009c00d0156005c023800f831200160048005004a23ac0068035000a003400b8009004a1a6411f83e9007212dc3ec8001003e25fc0148023002a12aa002c001007e0b4c0068001007e00d400780770d321f641f480090046369471984130be215fc1eb8004801f003c0068001007e00d434c823f07d200e425b87d90012008c009801500f6011c1bc81fb0176013a00ac5f1065610ba009c00101560eb487d87f0801f0034000803f006a1f6409f83e90012008c0e48a2d015625747a483ad0fe225fc084871313ee01ec73480e50a390036007802f08261a6c6d2904d026e0024011801307de27fc13c800d00ba123c00a400d801e3ab400080210012008c09b904d1b4a104c34d801307de27fc13c800d0a2a07d44108ed8802700bc020800f209a3ab46d2803b0002004c00a81c900321704079401988261a6c1a18da5209a04dc75680090046370c88887dd0a4a06640c8807b018e1a741bc91fd1b5a37e46fd401588261a6c6d281371d5a0024011802500320fa46e191110a4a12644ff82d92479004e017800f1b4a05e49618327012a0142007c18900260004007813521fe003400a80270066006428c84f70e7203940be40158026003c09a90ff001a01cc0fa8001002a0d2c1d6839b0042039476d84eb0e061c1c39a87890306) (ReplayFast.packedGroup 1 0x9001a001400780130022002c0008007000600fc00f80350fb204fc02280650e221c1400a8edb01310056018804301cd004602a83ad0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32449 : (runProg 6 (evenMask 217) (s32449,get4 s32449 0) p32449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h71 h74 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4655,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1101 21),Z5968,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2109 121),Z7008,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2946⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4957,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6452,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),Z7507,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3202⟩,⟨⟨Z645,(R Z5148 u36 36),Z645,Z645⟩,⟨(R Z1499 u85 85),(R Z6623 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7682 u116 116),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3351⟩,⟨⟨Z905,Z5463,Z905,Z905⟩,⟨Z1628,(R Z6848 u104 104),Z1628,Z1628⟩,⟨Z2786,(R (R Z7814 u104 104) u116 116),Z2786,Z2786⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4776 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,Z6020,Z1133,Z1133⟩,⟨Z2196,(R Z7031 u116 116),Z2196,Z2196⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z447 65),Z5010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1350 74),Z6490,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2382,Z7537,Z2382,Z2382⟩,Z3240⟩,⟨⟨(R u16 Z685 16),Z5282,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1516,(R Z6696 u116 116),Z1516,Z1516⟩,⟨(R u98 Z2573 98),(R Z7709 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3447⟩,⟨⟨(R Z934 u66 66),Z5600,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6873,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2845,(R Z7850 u116 116),Z2845,Z2845⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4831 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1149 21),Z6078,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2235 44),(R Z7339 u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5054,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1390 91),Z6526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R Z7563 u116 116),Z2424,Z2424⟩,Z3271⟩,⟨⟨(R u16 Z725 16),Z5371,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1542,(R Z6771 u104 104),Z1542,Z1542⟩,⟨(R Z2642 u116 116),Z7731,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3519⟩,⟨⟨Z1001,Z5720,Z1001,Z1001⟩,⟨(R u37 Z1878 37),Z6930,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u56 Z2866 56),Z3786⟩⟩,⟨⟨⟨Z247,(R Z4878 u8 8),Z247,Z247⟩,⟨(R u56 Z1219 56),Z6282,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2307 101),(R (R Z7373 u104 104) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3176⟩,⟨⟨(R u44 Z574 44),Z5091,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),(R Z6605 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z7659,Z2443,Z2443⟩,Z3303⟩,⟨⟨(R u16 Z800 16),Z5403,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1577,Z6820,Z1577,Z1577⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7791 u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3579⟩,⟨⟨(R Z1038 u116 116),(R Z5771 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1970 37),Z6979,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2929 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4740 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1105 21),Z5986,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2129 44),(R Z7013 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4964,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6462 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,Z7511,Z2358,Z2358⟩,Z3206⟩,⟨⟨(R Z665 u69 69),Z5165,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1503,Z6654,Z1503,Z1503⟩,⟨(R u121 Z2519 121),Z7686,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3357⟩,⟨⟨Z909,Z5478,Z909,Z909⟩,⟨Z1650,Z6853,Z1650,Z1650⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7833 u116 116),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4788 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z6046,Z1137,Z1137⟩,⟨Z2214,Z7035,Z2214,Z2214⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z489 74),(R Z5018 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1377 27),(R Z6501 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2405,(R Z7543 u104 104),Z2405,Z2405⟩,Z3251⟩,⟨⟨(R u74 Z702 74),Z5316,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,Z6719,Z1520,Z1520⟩,⟨Z2585,(R Z7719 u116 116),Z2585,Z2585⟩,Z3469⟩,⟨⟨(R u91 Z967 91),Z5633,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u36 36),(R Z6878 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2853 u120 120),Z3746⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4849 u8 8) u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1173 u7 7),(R Z6088 u116 116),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7345 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z544 91),Z5076,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R Z6570 u104 104),Z1394,Z1394⟩,⟨Z2431,Z7637,Z2431,Z2431⟩,Z3277⟩,⟨⟨(R u71 Z761 71),(R Z5379 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1548,Z6776,Z1548,Z1548⟩,⟨Z2649,(R (R Z7772 u104 104) u116 116),Z2649,Z2649⟩,Z3525⟩,⟨⟨Z1008,Z5730,Z1008,Z1008⟩,⟨(R u37 Z1883 37),Z6953,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u56 Z2870 56),Z3817⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4888 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1233,Z6354,Z1233,Z1233⟩,⟨(R u101 Z2316 101),(R Z7384 u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3187⟩,⟨⟨(R u74 Z593 74),Z5100,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,(R Z6610 u104 104),Z1447,Z1447⟩,⟨(R u44 Z2447 44),(R Z7664 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3312 u120 120)⟩,⟨⟨Z830,Z5432,Z830,Z830⟩,⟨(R u91 Z1586 91),(R Z6825 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2729 101),Z7795,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3604⟩,⟨⟨(R u21 Z1051 21),Z5799,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6984 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2933 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4752 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1109,(R Z5999 u104 104),Z1109,Z1109⟩,⟨(R u98 Z2160 98),(R Z7023 u116 116),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2975 121)⟩,⟨⟨Z391,Z4984,Z391,Z391⟩,⟨(R Z1328 u10 10),Z6471,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2368,(R Z7518 u116 116),Z2368,Z2368⟩,Z3210⟩,⟨⟨(R Z670 u69 69),Z5176,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,Z6668,Z1507,Z1507⟩,⟨(R u121 Z2532 121),Z7700,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3375⟩,⟨⟨Z916,Z5492,Z916,Z916⟩,⟨(R Z1657 u80 80),(R (R Z6859 u104 104) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2806,(R Z7837 u116 116),Z2806,Z2806⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4801 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z6058,Z1141,Z1141⟩,⟨(R Z2221 u108 108),(R Z7312 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3074⟩,⟨⟨(R u74 Z497 74),Z5027,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1381 91),Z6510,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,(R Z7553 u116 116),Z2412,Z2412⟩,Z3260⟩,⟨⟨Z706,Z5352,Z706,Z706⟩,⟨Z1527,Z6726,Z1527,Z1527⟩,⟨Z2594,(R Z7723 u116 116),Z2594,Z2594⟩,Z3475⟩,⟨⟨(R u91 Z979 91),Z5656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,Z6882,Z1811,Z1811⟩,(R Z2857 u120 120),Z3752⟩⟩,⟨⟨⟨Z184,(R Z4853 u8 8),Z184,Z184⟩,⟨(R u71 Z1184 71),Z6098,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z2278 37),Z7352,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z554 91),Z5081,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z6580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z7641,Z2435,Z2435⟩,(R u56 Z3282 56)⟩,⟨⟨(R u71 Z768 71),Z5388,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1552,Z6797,Z1552,Z1552⟩,⟨(R u56 Z2658 56),Z7782,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3550⟩,⟨⟨Z1018,Z5735,Z1018,Z1018⟩,⟨(R u101 Z1896 101),Z6957,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 Z2874 56),Z3833⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4910,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1241,(R Z6370 u104 104),Z1241,Z1241⟩,⟨Z2325,Z7389,Z2325,Z2325⟩,Z3194⟩,⟨⟨Z624,Z5116,Z624,Z624⟩,⟨(R u21 Z1467 21),(R (R Z6615 u104 104) u116 116),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u44 Z2452 44),(R Z7674 u116 116),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3317⟩,⟨⟨(R u65 Z859 65),(R Z5444 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z6830,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),(R Z7806 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3615⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5850,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u56 Z2019 56),Z6989,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u121 Z2938 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4760 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z6010,Z1113,Z1113⟩,⟨Z2170,(R Z7027 u116 116),Z2170,Z2170⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z429 u10 10),Z4996,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1345 74),(R Z6480 u116 116),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2377 u102 102),Z7533,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3233⟩,⟨⟨(R u16 Z675 16),Z5191,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1512,(R Z6692 u116 116),Z1512,Z1512⟩,⟨Z2554,Z7704,Z2554,Z2554⟩,Z3410⟩,⟨⟨Z927,Z5566,Z927,Z927⟩,⟨(R u98 Z1752 98),Z6869,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u56 Z2815 56),(R Z7843 u116 116),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4806 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1145 u85 85),(R Z6069 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2227 44),Z7332,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5036,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1385 91),Z6521,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2417,(R Z7557 u116 116),Z2417,Z2417⟩,Z3265⟩,⟨⟨(R u74 Z716 74),Z5365,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1535,Z6730,Z1535,Z1535⟩,⟨Z2616,(R Z7727 u116 116),Z2616,Z2616⟩,Z3495⟩,⟨⟨Z989,Z5691,Z989,Z989⟩,⟨(R Z1815 u97 97),(R Z6924 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2862 56),Z3757⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4861 u8 8) u36 36),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1201,(R Z6262 u104 104),Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z7367,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172⟩,⟨⟨Z560,Z5086,Z560,Z560⟩,⟨(R u91 Z1423 91),(R Z6588 u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2439 16),Z7655,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3294⟩,⟨⟨(R u16 Z783 16),Z5397,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),(R Z6802 u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2700,Z7786,Z2700,Z2700⟩,Z3572⟩,⟨⟨Z1029,Z5751,Z1029,Z1029⟩,⟨(R u37 Z1959 37),(R Z6974 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2878 56),Z3854⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4943,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1251 u120 120),(R Z6386 u116 116),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2345,Z7501,Z2345,Z2345⟩,Z3198⟩,⟨⟨(R Z639 u5 5),Z5131,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1494 u85 85),(R Z6619 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,(R Z7678 u116 116),Z2464,Z2464⟩,Z3326⟩,⟨⟨Z883,Z5457,Z883,Z883⟩,⟨(R u16 Z1620 16),(R Z6835 u116 116),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u56 Z2764 56),(R Z7810 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3644⟩,⟨⟨(R u21 Z1097 21),Z5872,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u121 Z2093 121),Z7004,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121),(R (R Z4011 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4667,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1102 21),Z5974,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2112 u97 97),(R Z7010 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4958,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6458,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R Z7508 u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3203⟩,⟨⟨Z647,(R Z5149 u36 36),Z647,Z647⟩,⟨Z1500,(R Z6624 u104 104),Z1500,Z1500⟩,⟨(R u57 Z2490 57),(R Z7683 u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3352⟩,⟨⟨Z906,(R Z5466 u36 36),Z906,Z906⟩,⟨Z1641,Z6850,Z1641,Z1641⟩,⟨Z2788,(R Z7815 u104 104),Z2788,Z2788⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4784 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z6022,Z1134,Z1134⟩,⟨Z2207,(R Z7032 u116 116),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),(R Z5013 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1352 74),Z6492,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2394,(R Z7540 u104 104),Z2394,Z2394⟩,Z3241⟩,⟨⟨(R u16 Z686 16),Z5289,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1517,(R Z6698 u116 116),Z1517,Z1517⟩,⟨Z2574,(R Z7710 u104 104),Z2574,Z2574⟩,Z3449⟩,⟨⟨(R Z935 u66 66),Z5601,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z6874 u116 116),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2847,(R Z7851 u116 116),Z2847,Z2847⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4838 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1150 21),Z6082,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2236 44),Z7340,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z512,Z5058,Z512,Z512⟩,⟨(R u91 Z1391 91),Z6530,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z7564,Z2427,Z2427⟩,(R u56 Z3272 56)⟩,⟨⟨(R u16 Z728 16),(R Z5374 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1544,Z6773,Z1544,Z1544⟩,⟨(R Z2644 u116 116),Z7732,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3521⟩,⟨⟨Z1002,Z5725,Z1002,Z1002⟩,⟨(R u37 Z1879 37),Z6947,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2867 56),Z3810⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4884 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z6284,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2310 101),(R Z7374 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨(R u16 Z582 16),(R Z5092 u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1428 91),(R Z6606 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2444 16),(R Z7661 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3306⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5405,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1580 91),(R Z6821 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7792 u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3589⟩,⟨⟨(R Z1039 u116 116),(R Z5776 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1972 37),Z6980,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2930 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4741 u8 8) u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1106,Z5994,Z1106,Z1106⟩,⟨(R u98 Z2148 98),(R Z7014 u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z380 71),Z4979,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6463 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2361,Z7513,Z2361,Z2361⟩,Z3207⟩,⟨⟨(R Z666 u69 69),Z5172,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1504,(R Z6658 u116 116),Z1504,Z1504⟩,⟨(R u121 Z2523 121),Z7687,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3359⟩,⟨⟨Z910,Z5481,Z910,Z910⟩,⟨(R Z1653 u80 80),Z6854,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7834,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4789 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z6048,Z1138,Z1138⟩,⟨(R Z2217 u108 108),Z7036,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z491 74),Z5021,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1378 91),(R Z6502 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R Z7544 u104 104),Z2406,Z2406⟩,Z3257⟩,⟨⟨(R u74 Z703 74),Z5320,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1521,Z6722,Z1521,Z1521⟩,⟨(R u98 Z2586 98),Z7720,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3470⟩,⟨⟨(R u91 Z971 91),Z5635,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),(R Z6879 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2854 u120 120),Z3747⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4850 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u71 Z1180 71),Z6090,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7347,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z546 91),Z5077,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R Z6571 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,Z7638,Z2432,Z2432⟩,(R u56 Z3278 56)⟩,⟨⟨(R u71 Z764 71),Z5382,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1549,Z6777,Z1549,Z1549⟩,⟨(R u56 Z2652 56),(R Z7773 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3536⟩,⟨⟨Z1009,Z5731,Z1009,Z1009⟩,⟨(R u37 Z1885 37),Z6954,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2871 56),Z3823⟩⟩,⟨⟨⟨Z287,(R Z4895 u8 8),Z287,Z287⟩,⟨Z1235,Z6356,Z1235,Z1235⟩,⟨(R u101 Z2317 101),Z7385,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3188⟩,⟨⟨(R u74 Z605 74),Z5101,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u21 Z1449 21),(R Z6612 u104 104),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z7665 u104 104),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5436,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1590 91),Z6826,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2732 101),(R Z7803 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3610⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5818,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6986,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2934 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4753 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,(R Z6000 u104 104),Z1110,Z1110⟩,⟨(R u98 (R u74 Z2161 74) 98),Z7024,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4989,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1330 u10 10),Z6472,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2371,Z7519,Z2371,Z2371⟩,Z3211⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨Z1508,(R Z6674 u116 116),Z1508,Z1508⟩,⟨(R Z2537 u97 97),(R Z7701 u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3376⟩,⟨⟨Z918,Z5493,Z918,Z918⟩,⟨(R Z1658 u80 80),(R Z6860 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2808 56),(R Z7838 u116 116),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4802 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u85 85),Z6060,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2222,(R Z7316 u116 116),Z2222,Z2222⟩,Z3091⟩,⟨⟨(R u74 Z498 74),Z5029,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1382 91),Z6514,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,Z7554,Z2414,Z2414⟩,Z3262⟩,⟨⟨Z707,(R Z5353 u36 36),Z707,Z707⟩,⟨Z1531,(R Z6727 u116 116),Z1531,Z1531⟩,⟨Z2600,Z7724,Z2600,Z2600⟩,Z3488⟩,⟨⟨(R u91 Z980 91),Z5661,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u97 97),Z6920,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2858,Z3753⟩⟩,⟨⟨⟨Z185,(R Z4856 u8 8),Z185,Z185⟩,⟨(R u71 Z1193 71),Z6246,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z2281 37),(R Z7362 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z555 91),Z5082,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z6582,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),Z7642,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u71 Z770 71),Z5390,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1554 27),(R Z6798 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2660 56),(R Z7783 u116 116),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3563⟩,⟨⟨Z1021,Z5736,Z1021,Z1021⟩,⟨(R u101 Z1901 101),Z6958,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u56 Z2875 56),Z3835⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4914,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z1244,(R Z6371 u104 104),Z1244,Z1244⟩,⟨Z2329,(R Z7392 u116 116),Z2329,Z2329⟩,Z3195⟩,⟨⟨Z628,Z5120,Z628,Z628⟩,⟨Z1470,(R (R Z6616 u104 104) u116 116),Z1470,Z1470⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7675,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3319⟩,⟨⟨(R u65 Z866 65),Z5447,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z6831 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2748 u85 85),(R Z7807 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3616⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5851,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6991,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2939 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4761 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z6014 u116 116),Z1114,Z1114⟩,⟨(R u44 Z2172 44),Z7028,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5000,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1347 74),Z6482,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2379 u102 102),Z7534,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3234⟩,⟨⟨Z679,Z5211,Z679,Z679⟩,⟨Z1513,(R Z6693 u116 116),Z1513,Z1513⟩,⟨Z2556,(R Z7706 u104 104),Z2556,Z2556⟩,Z3441⟩,⟨⟨(R Z930 u66 66),Z5587,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6870 u116 116),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2817,(R Z7844 u116 116),Z2817,Z2817⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4811 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),(R Z6070 u104 104),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2229 44),Z7334,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5039,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1387 91),Z6522,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7559,Z2418,Z2418⟩,(R u56 Z3266 56)⟩,⟨⟨Z717,Z5366,Z717,Z717⟩,⟨Z1537,Z6767,Z1537,Z1537⟩,⟨Z2632,(R Z7728 u116 116),Z2632,Z2632⟩,Z3496⟩,⟨⟨Z992,(R Z5710 u36 36),Z992,Z992⟩,⟨(R Z1817 u97 97),Z6926,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u56 Z2863 56),Z3763⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4865 u8 8) u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1206,(R Z6263 u104 104),Z1206,Z1206⟩,⟨(R u37 Z2294 37),Z7368,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3173⟩,⟨⟨Z565,Z5088,Z565,Z565⟩,⟨(R u91 Z1424 91),Z6590,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),(R Z7656 u116 116),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3296⟩,⟨⟨(R u16 Z796 16),Z5400,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1564 27),Z6803,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),(R Z7787 u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩,⟨⟨Z1032,Z5752,Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z6976,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2879 56),Z3858⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4944,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R Z1252 u120 120),(R Z6388 u116 116),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2348,Z7503,Z2348,Z2348⟩,Z3199⟩,⟨⟨(R Z640 u5 5),Z5136,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),(R Z6620 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7679,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3327⟩,⟨⟨Z894,Z5459,Z894,Z894⟩,⟨(R u16 Z1622 16),Z6836,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u56 Z2768 56),(R Z7811 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3645⟩,⟨⟨(R u21 Z1098 21),Z5954,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2096 121),(R Z7005 u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121),(R Z4043 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1103 21),Z5982,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2117,(R Z7011 u104 104),Z2117,Z2117⟩,(R u57 Z2950 57)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4959,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6460,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2355 u38 38),Z7509,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3204⟩,⟨⟨Z648,(R Z5150 u36 36),Z648,Z648⟩,⟨Z1501,(R Z6626 u104 104),Z1501,Z1501⟩,⟨(R u57 Z2499 57),(R Z7684 u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3353⟩,⟨⟨Z907,Z5473,Z907,Z907⟩,⟨Z1645,Z6851,Z1645,Z1645⟩,⟨Z2797,(R Z7816 u104 104),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4786 u8 8),Z88,Z88⟩,⟨Z1135,Z6038,Z1135,Z1135⟩,⟨Z2209,(R Z7033 u116 116),Z2209,Z2209⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z486 74),(R Z5014 u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1353 74),Z6498,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2403,(R Z7541 u104 104),Z2403,Z2403⟩,Z3245⟩,⟨⟨(R u16 Z687 16),Z5297,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1518,Z6702,Z1518,Z1518⟩,⟨(R u98 Z2577 98),(R Z7711 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3465⟩,⟨⟨(R u27 Z941 27),Z5606,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z6875,Z1765,Z1765⟩,Z2850,Z3743⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4842 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R Z6086 u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2239 44),Z7341,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z528 27),Z5066,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1392 91),Z6532,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z7634,Z2429,Z2429⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 Z734 16),(R Z5375 u36 36),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1546,Z6774,Z1546,Z1546⟩,⟨(R Z2645 u116 116),(R Z7770 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3522⟩,⟨⟨Z1003,Z5727,Z1003,Z1003⟩,⟨(R u37 Z1880 37),Z6950,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2868 56),Z3811⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4886 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1228,Z6286,Z1228,Z1228⟩,⟨(R u101 Z2311 101),(R Z7375 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3180⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5095,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u91 Z1429 91),(R Z6607 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2445 16),(R Z7662 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3309⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5409,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z6823,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7793 u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3598⟩,⟨⟨(R Z1040 u116 116),Z5789,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1995 101),Z6981,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2931 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4744 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,Z5996,Z1107,Z1107⟩,⟨(R u74 Z2150 74),(R Z7015 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z382 71),Z4980,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6464 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R Z7514 u104 104),Z2365,Z2365⟩,Z3208⟩,⟨⟨(R Z668 u69 69),Z5173,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,(R Z6660 u116 116),Z1505,Z1505⟩,⟨(R u121 Z2525 121),(R Z7697 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3372⟩,⟨⟨Z913,Z5485,Z913,Z913⟩,⟨(R Z1655 u80 80),(R Z6857 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2804 u102 102),Z7835,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4792 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1139,Z6054,Z1139,Z1139⟩,⟨(R Z2219 u108 108),Z7308,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z492 74),Z5022,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1379 91),(R Z6503 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2409,(R Z7545 u104 104),Z2409,Z2409⟩,Z3258⟩,⟨⟨(R u74 Z704 74),Z5333,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1524,(R Z6723 u104 104),Z1524,Z1524⟩,⟨(R u98 Z2587 98),Z7721,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3471⟩,⟨⟨(R u91 Z973 91),Z5636,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1789 u36 36),(R Z6880 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2855 u120 120),Z3749⟩⟩,⟨⟨⟨Z172,(R Z4851 u8 8),Z172,Z172⟩,⟨(R u71 Z1182 71),Z6094,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7349 u116 116),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z548 91),(R Z5078 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z6572 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,(R Z7639 u116 116),Z2433,Z2433⟩,(R u56 Z3279 56)⟩,⟨⟨(R u71 Z765 71),Z5383,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1550,Z6794,Z1550,Z1550⟩,⟨(R u56 Z2654 56),(R Z7774 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3539⟩,⟨⟨Z1011,Z5732,Z1011,Z1011⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6955 u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u56 Z2872 56),Z3829⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4902 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1238,Z6368,Z1238,Z1238⟩,⟨(R u101 Z2320 101),Z7386,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5108,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u21 Z1455 21),(R (R Z6613 u104 104) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2450 16),(R Z7666 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5441,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1591 91),Z6827,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2734 101),(R (R Z7804 u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3613⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5820,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6987,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2935 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4757 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1111,Z6006,Z1111,Z1111⟩,⟨(R u74 Z2162 74),Z7025,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2977 121)⟩,⟨⟨Z406,Z4991,Z406,Z406⟩,⟨(R Z1331 u10 10),Z6474,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2374,Z7521,Z2374,Z2374⟩,Z3219⟩,⟨⟨(R u16 Z673 16),Z5178,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1509,(R Z6676 u116 116),Z1509,Z1509⟩,⟨Z2541,Z7702,Z2541,Z2541⟩,Z3378⟩,⟨⟨Z922,Z5507,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6861 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2811 56),(R Z7839 u116 116),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4803 u8 8) u36 36),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1143 u85 85),Z6066,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2224 44),Z7317,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u74 Z501 74),Z5033,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1383 91),Z6516,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,Z7555,Z2415,Z2415⟩,Z3263⟩,⟨⟨(R u74 Z714 74),(R Z5363 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1533,Z6728,Z1533,Z1533⟩,⟨Z2606,Z7725,Z2606,Z2606⟩,Z3489⟩,⟨⟨(R u91 Z982 91),(R Z5665 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u97 97),Z6921,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u56 Z2860 56),Z3754⟩⟩,⟨⟨⟨Z186,(R Z4857 u8 8),Z186,Z186⟩,⟨(R u71 Z1194 71),Z6258,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z2284 37),Z7364,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z557 91),Z5083,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z6584,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z7652 u104 104),Z2437,Z2437⟩,Z3291⟩,⟨⟨(R Z773 u80 80),Z5392,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),Z6800,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2662,Z7784,Z2662,Z2662⟩,Z3564⟩,⟨⟨Z1026,Z5737,Z1026,Z1026⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u56 Z2876 56),Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4937,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1249 u120 120),(R Z6372 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2341,(R Z7393 u116 116),Z2341,Z2341⟩,Z3196⟩,⟨⟨Z630,Z5125,Z630,Z630⟩,⟨Z1476,(R Z6617 u104 104),Z1476,Z1476⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7676,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3321⟩,⟨⟨(R u65 Z872 65),Z5452,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1598 91),Z6833,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2753,(R (R Z7808 u104 104) u116 116),Z2753,Z2753⟩,Z3620⟩,⟨⟨Z1095,Z5852,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R Z7001 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2940 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z4765 u8 8),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1115,(R Z6016 u116 116),Z1115,Z1115⟩,⟨(R u44 Z2175 44),Z7029,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5004,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1348,Z6484,Z1348,Z1348⟩,⟨(R Z2380 u102 102),(R Z7535 u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3236⟩,⟨⟨Z680,(R Z5269 u36 36),Z680,Z680⟩,⟨Z1514,(R Z6694 u116 116),Z1514,Z1514⟩,⟨Z2563,(R Z7707 u104 104),Z2563,Z2563⟩,Z3443⟩,⟨⟨(R Z932 u66 66),Z5591,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6871,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2824,Z7846,Z2824,Z2824⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4819 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R Z6071 u104 104),Z1147,Z1147⟩,⟨(R u44 Z2230 44),(R Z7335 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5040,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1388 91),Z6523,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,(R Z7561 u116 116),Z2420,Z2420⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z721 u80 80),Z5367,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1540,Z6768,Z1540,Z1540⟩,⟨Z2639,(R Z7729 u116 116),Z2639,Z2639⟩,Z3508⟩,⟨⟨Z995,Z5717,Z995,Z995⟩,⟨(R u98 Z1848 98),(R Z6928 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u56 Z2864 56),Z3775⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4871 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u56 Z1208 56),(R Z6264 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z2296 37),(R Z7371 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3174⟩,⟨⟨(R u16 Z570 16),Z5089,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1425 91),Z6594,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z7657,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3300⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5401,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1565 27),Z6804,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2706 37),Z7788,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3575⟩,⟨⟨Z1036,(R Z5761 u36 36),Z1036,Z1036⟩,⟨(R u37 Z1961 37),Z6977,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2881 56),Z3859⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4945,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1253 u120 120),Z6396,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2350 u38 38),(R Z7504 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3200⟩,⟨⟨(R Z642 u5 5),Z5141,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1496,(R Z6621 u104 104),Z1496,Z1496⟩,⟨(R (R Z2485 u80 80) u104 104),Z7680,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3328⟩,⟨⟨Z898,Z5461,Z898,Z898⟩,⟨(R u16 Z1625 16),Z6837,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2778 u38 38),(R (R Z7812 u104 104) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3647⟩,⟨⟨(R u21 Z1099 21),Z5956,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2102 121),Z7006,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2944 121),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4736 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1104 21),Z5984,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2118 44),(R (R Z7012 u104 104) u116 116),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4963,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6461 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z7510,Z2356,Z2356⟩,Z3205⟩,⟨⟨Z660,(R Z5154 u36 36),Z660,Z660⟩,⟨Z1502,(R Z6628 u104 104),Z1502,Z1502⟩,⟨(R u121 Z2516 121),Z7685,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3355⟩,⟨⟨Z908,Z5474,Z908,Z908⟩,⟨Z1647,(R Z6852 u116 116),Z1647,Z1647⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7817 u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4787 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,Z6040,Z1136,Z1136⟩,⟨Z2211,Z7034,Z2211,Z2211⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z488 74),(R Z5016 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1355,Z6500,Z1355,Z1355⟩,⟨Z2404,(R (R Z7542 u104 104) u116 116),Z2404,Z2404⟩,Z3246⟩,⟨⟨Z691,Z5315,Z691,Z691⟩,⟨Z1519,Z6704,Z1519,Z1519⟩,⟨(R u98 Z2584 98),Z7718,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3467⟩,⟨⟨(R u27 Z945 27),(R Z5610 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u36 36),Z6876,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2852,Z3745⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4846 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1163 21),(R Z6087 u116 116),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2242 44),Z7342,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z541 91),Z5073,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R Z6569 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R Z7635 u104 104),Z2430,Z2430⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z750 u7 7),(R Z5376 u36 36),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1547,(R Z6775 u116 116),Z1547,Z1547⟩,⟨(R u56 Z2648 56),(R Z7771 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3524⟩,⟨⟨Z1005,Z5729,Z1005,Z1005⟩,⟨(R u37 Z1882 37),(R Z6951 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u56 Z2869 56),Z3816⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4887 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1230,Z6288,Z1230,Z1230⟩,⟨(R u101 Z2313 101),(R Z7376 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3186⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5099,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u91 Z1430 91),(R Z6608 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),(R (R Z7663 u104 104) u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5431,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z6824,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7794,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3603⟩,⟨⟨(R Z1041 u116 116),Z5793,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1996 101),Z6983,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2932 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4748 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5998 u104 104),Z1108,Z1108⟩,⟨(R u98 (R u74 Z2152 74) 98),Z7022,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z385 71),(R Z4981 u36 36),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1307,Z6470,Z1307,Z1307⟩,⟨Z2367,Z7517,Z2367,Z2367⟩,Z3209⟩,⟨⟨(R Z669 u69 69),Z5175,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1506,Z6666,Z1506,Z1506⟩,⟨(R u121 Z2529 121),Z7699,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3373⟩,⟨⟨Z914,Z5491,Z914,Z914⟩,⟨(R Z1656 u80 80),(R Z6858 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7836,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4797 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z6056,Z1140,Z1140⟩,⟨(R Z2220 u108 108),Z7311,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z495 74),Z5026,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1380 91),(R Z6504 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,Z7552,Z2411,Z2411⟩,Z3259⟩,⟨⟨Z705,Z5341,Z705,Z705⟩,⟨Z1526,Z6725,Z1526,Z1526⟩,⟨(R Z2589 u116 116),Z7722,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3472⟩,⟨⟨(R u91 Z977 91),Z5655,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z6881,Z1799,Z1799⟩,(R Z2856 u120 120),Z3750⟩⟩,⟨⟨⟨Z174,(R Z4852 u8 8),Z174,Z174⟩,⟨Z1183,Z6096,Z1183,Z1183⟩,⟨Z2276,Z7350,Z2276,Z2276⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z550 91),Z5079,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),Z6578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,Z7640,Z2434,Z2434⟩,(R u56 Z3281 56)⟩,⟨⟨Z766,Z5387,Z766,Z766⟩,⟨Z1551,Z6795,Z1551,Z1551⟩,⟨Z2656,(R Z7775 u104 104),Z2656,Z2656⟩,Z3546⟩,⟨⟨Z1016,Z5733,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z6956,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 Z2873 56),Z3830⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z4906,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1239,(R Z6369 u104 104),Z1239,Z1239⟩,⟨(R u101 Z2322 101),(R Z7388 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨Z618,Z5115,Z618,Z618⟩,⟨(R u21 Z1461 21),(R (R Z6614 u104 104) u116 116),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u16 Z2451 16),Z7673,(R u16 Z2451 16),(R u16 Z2451 16)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5443,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1592 91),Z6828,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),(R Z7805 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3614⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5829,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6988 u116 116),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 Z2936 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4759 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z6008,Z1112,Z1112⟩,⟨(R u98 (R u74 Z2163 74) 98),Z7026,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z417 1),(R Z4992 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1332 u10 10),(R Z6478 u116 116),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R Z2376 u102 102),(R Z7531 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3232⟩,⟨⟨(R u16 Z674 16),Z5180,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1511,Z6682,Z1511,Z1511⟩,⟨Z2545,Z7703,Z2545,Z2545⟩,Z3380⟩,⟨⟨Z924,(R Z5544 u36 36),Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6862 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 Z2813 56),Z7840,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4804 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1144 u85 85),Z6068,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2226 44),Z7318,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u74 Z504 74),Z5034,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1384 91),(R Z6518 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,Z7556,Z2416,Z2416⟩,Z3264⟩,⟨⟨(R u74 Z715 74),Z5364,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1534,Z6729,Z1534,Z1534⟩,⟨Z2613,Z7726,Z2613,Z2613⟩,Z3491⟩,⟨⟨Z985,Z5688,Z985,Z985⟩,⟨(R Z1814 u97 97),Z6923,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u56 Z2861 56),Z3756⟩⟩,⟨⟨⟨Z187,(R Z4858 u8 8),Z187,Z187⟩,⟨(R Z1196 u85 85),(R Z6261 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),(R Z7366 u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨(R u91 Z558 91),Z5085,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z6586 u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z7654,Z2438,Z2438⟩,Z3293⟩,⟨⟨(R u16 Z778 16),Z5394,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1559 27),Z6801,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u56 Z2665 56),Z7785,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3566⟩,⟨⟨Z1027,Z5750,Z1027,Z1027⟩,⟨Z1958,Z6973,Z1958,Z1958⟩,(R u56 Z2877 56),Z3841⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4942 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1250 u120 120),Z6378,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2342,Z7395,Z2342,Z2342⟩,Z3197⟩,⟨⟨Z631,Z5127,Z631,Z631⟩,⟨Z1483,(R Z6618 u104 104),Z1483,Z1483⟩,⟨(R u16 Z2455 16),Z7677,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3325⟩,⟨⟨(R Z878 u85 85),(R Z5454 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,Z6834,Z1606,Z1606⟩,⟨Z2762,(R Z7809 u104 104),Z2762,Z2762⟩,Z3642⟩,⟨⟨(R u21 Z1096 21),Z5854,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2086,Z7003,Z2086,Z2086⟩,(R u121 Z2941 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4766 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,Z6018,Z1132,Z1132⟩,⟨(R u44 Z2179 44),Z7030,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5005,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1349 74),Z6488,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2381 u102 102),Z7536,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3239⟩,⟨⟨Z681,Z5277,Z681,Z681⟩,⟨Z1515,(R Z6695 u116 116),Z1515,Z1515⟩,⟨(R Z2565 u34 34),(R (R Z7708 u104 104) u116 116),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3446⟩,⟨⟨(R Z933 u66 66),Z5596,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6872,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2843,(R Z7849 u116 116),Z2843,Z2843⟩,Z3727⟩⟩,⟨⟨⟨Z141,(R Z4827 u8 8),Z141,Z141⟩,⟨Z1148,(R Z6072 u104 104),Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z7337,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3105⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5041,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1389 91),Z6524,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,(R Z7562 u116 116),Z2421,Z2421⟩,Z3270⟩,⟨⟨Z724,Z5370,Z724,Z724⟩,⟨Z1541,Z6770,Z1541,Z1541⟩,⟨(R Z2641 u116 116),Z7730,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3517⟩,⟨⟨Z999,Z5718,Z999,Z999⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6929,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u56 Z2865 56),Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4876 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u56 Z1210 56),(R Z6278 u116 116),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2304 101),(R Z7372 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3175⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5090,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u91 Z1426 91),Z6596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7658,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3302⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5402,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1572 27),Z6818,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2708 37),Z7789,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3577⟩,⟨⟨(R Z1037 u116 116),(R Z5765 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1969 37),(R Z6978 u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2915 57),Z3860⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4949,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6450,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),Z7506,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3201⟩,⟨⟨(R Z643 u5 5),Z5146,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1498 u85 85),(R Z6622 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7681,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3341⟩,⟨⟨Z904,Z5462,Z904,Z904⟩,⟨(R u16 Z1626 16),Z6838,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2784,(R (R Z7813 u104 104) u116 116),Z2784,Z2784⟩,Z3649⟩,⟨⟨(R u21 Z1100 21),Z5966,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2106 121),Z7007,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2945 121),Z4343⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32449 ok32449)
