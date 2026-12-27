import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s18792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5903651735997144842254) (lf 57349) (lf 57349)) (lf 61026184060943) (lf 16040911075) (lf 774704907478728732)) (node (node (lf 10805715085) (lf 1071941381091983386) (lf 10805715085) (lf 10805715085)) (lf 12953526441) (lf 2056437) (lf 7084387488397454164012)) (node (node (lf 51131384569869) (lf 1071953475720052784) (lf 51131384569869) (lf 51131384569869)) (lf 1468229558850879494) (lf 1148555360443678910) (lf 1071955127940530202)) (node (lf 88253503491431971867082756) (lf 14832853203) (lf 3506491) (lf 12013535312))) (node (node (node (lf 2617368583) (lf 6493992582353198022670) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 1925227) (lf 131953476108340)) (node (node (lf 10182981059645553180676) (lf 792721499374354464) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 35738221977645) (lf 16980549845) (lf 1135043461646352504)) (node (node (lf 34636696870927) (lf 129750962896956) (lf 34636696870927) (lf 34636696870927)) (lf 1941709) (lf 3383707) (lf 1071955128343183392)) (node (lf 15503515783) (lf 12839492374438441861148) (lf 3162443) (lf 639588118269378572))) (node (node (node (lf 221195) (lf 78073915998222) (lf 221195) (lf 221195)) (lf 417811) (lf 1639370194860933164) (lf 136355549151352)) (node (node (lf 50031738740763) (lf 8781641058972081029152) (lf 50031738740763) (lf 50031738740763)) (lf 12953575611) (lf 2056315) (lf 990868891822161932)) (node (lf 53328528793629) (lf 6107603027) (lf 3277077) (lf 990888683031461936)) (node (lf 1450153) (lf 1144037465017401502) (lf 3293533) (lf 720652911562194956))) (node (node (node (lf 9961593105863866925062) (lf 8707583863400931000346) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1515687) (lf 140203907735787) (lf 8265006121918684200988)) (node (node (lf 51129505521691) (lf 1062939679261327396) (lf 51129505521691) (lf 51129505521691)) (lf 106115691323553) (lf 70926889492541) (lf 1062947927880466446)) (node (lf 8265006124671624741008) (lf 1761431) (lf 3178789) (lf 129754385449020)) (node (lf 59926403915789) (lf 64328745918501) (lf 3424627) (lf 792710508821479436)))) (node (node (node (node (lf 155655) (lf 693632413309550606) (lf 155655) (lf 155655)) (lf 11879702671) (lf 16711999717) (lf 85771571232796)) (node (node (lf 792721505079378060) (lf 1071941381092147226) (lf 792721505079378060) (lf 792721505079378060)) (lf 11585104751533025091634) (lf 2056419) (lf 1080969475228434476)) (node (node (lf 121506840682637) (lf 990888683635441712) (lf 121506840682637) (lf 121506840682637)) (lf 876623) (lf 70927023808577) (lf 87964957171744)) (node (lf 88255274414894044227608580) (lf 2056411) (lf 3309885) (lf 1112518865097424988))) (node (node (node (lf 1368199) (lf 8707601871202370748430) (lf 1368199) (lf 1368199)) (lf 1369129474381414440) (lf 16040960235) (lf 131953878761530)) (node (node (lf 10671546503) (lf 8781442900588476366880) (lf 10671546503) (lf 10671546503)) (lf 95507501207548606221221916) (lf 16443416757) (lf 806229005090111500)) (node (node (lf 10805829783) (lf 120954869743696) (lf 10805829783) (lf 10805829783)) (lf 15906480269) (lf 3260685) (lf 806241101328810020)) (node (lf 31339370061861) (lf 8265136760400524181660) (lf 3178833) (lf 5903651734897633214476))) (node (node (node (lf 1206988891270258698) (lf 78073916162062) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1466515) (lf 139104127590573) (lf 6641539521041959993372)) (node (node (lf 85232590957988797898440714) (lf 1071944680835235872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12819325087) (lf 8523833403) (lf 1071955127001006092)) (node (lf 53330676293657) (lf 1744981) (lf 3490073) (lf 1071955129416925232)) (node (lf 128655344124076) (lf 53332555735073) (lf 3178861) (lf 720652914783420428))) (node (node (node (lf 96216999387271) (lf 738675006653104154) (lf 96216999387271) (lf 96216999387271)) (lf 1466519) (lf 140203907735727) (lf 1135039057962696732)) (node (node (lf 33537051025421) (lf 8781641061171104284708) (lf 33537051025421) (lf 33537051025421)) (lf 106115624272032) (lf 139105067180253) (lf 1112477079225761818)) (node (lf 11208532131) (lf 16711950549) (lf 3424553) (lf 16576938044)) (node (lf 15906250925) (lf 15906676963) (lf 3424633) (lf 1071933684510588940)))) (node (node (node (node (lf 1335431) (lf 6051252710184853962766) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 16175112361) (lf 810734804009386014)) (node (node (lf 1812127763) (lf 1071941382300352538) (lf 1812127763) (lf 1812127763)) (lf 1126004372998078618) (lf 1728691) (lf 8264979113515059462196)) (node (node (lf 990879889489084556) (lf 120952453726268) (lf 990879889489084556) (lf 990879889489084556)) (lf 1695949) (lf 14167680482238421467232) (lf 87968916832288)) (node (lf 1026919682631049378) (lf 1810525) (lf 3440961) (lf 135804451029084))) (node (node (node (lf 11342651537) (lf 8117360104038119899150) (lf 11342651537) (lf 11342651537)) (lf 106114751766697) (lf 16040943843) (lf 1135012668878323776)) (node (node (lf 3825475609) (lf 1062937480237908000) (lf 3825475609) (lf 3825475609)) (lf 1564735) (lf 2040055) (lf 806241099718197260)) (node (node (lf 87421577519247) (lf 8781713149551467921500) (lf 87421577519247) (lf 87421577519247)) (lf 5436465167) (lf 3211535) (lf 1112510065246175268)) (node (lf 11879653543) (lf 9298167940976408625308) (lf 3293521) (lf 693631313797922828))) (node (node (node (lf 94568470151309) (lf 8781713106670514438158) (lf 94568470151309) (lf 94568470151309)) (lf 7852171301) (lf 9298240007368015970476) (lf 774704902646890524)) (node (node (lf 981871590655615122) (lf 8707655926492527198244) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325151) (lf 17114816747) (lf 806232303759261710)) (node (lf 10625756967207516225560) (lf 1745107) (lf 3277083) (lf 96765614153776)) (node (lf 33538393350181) (lf 15101304993) (lf 3309933) (lf 8117306059743079727116))) (node (node (node (lf 927837190414786694) (lf 792718200839471130) (lf 927837190414786694) (lf 927837190414786694)) (lf 1515577) (lf 8855513644349823500462) (lf 8264916056523206393896)) (node (node (lf 4093911069) (lf 1071946879858491428) (lf 4093911069) (lf 4093911069)) (lf 15369674957) (lf 1139548161054703836) (lf 1112485875318915098)) (node (lf 1859747) (lf 136353804877976) (lf 3211569) (lf 135804450734160)) (node (lf 97318390243469) (lf 1941733) (lf 3539325) (lf 1071933684510752780)))) (node (node (node (node (lf 2483134469) (lf 8117288046444081840142) (lf 2483134469) (lf 2483134469)) (lf 16040452239) (lf 131956832239784) (lf 864786795630952494)) (node (node (lf 10182836931263069306884) (lf 8117306070738196004896) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 68723839311931) (lf 7852564565) (lf 8265006138411358617658)) (node (node (lf 18144022454287) (lf 1062970465587003452) (lf 18144022454287) (lf 18144022454287)) (lf 1925327) (lf 3227907) (lf 990879886938439712)) (node (lf 11745435815) (lf 68725987057749) (lf 3211591) (lf 5903597691702104670220))) (node (node (node (lf 11275534470) (lf 78070694772750) (lf 11275534470) (lf 11275534470)) (lf 106114751733905) (lf 2056427) (lf 131955757809750)) (node (node (lf 12416458905) (lf 1062937480238071840) (lf 12416458905) (lf 12416458905)) (lf 4228341807) (lf 2039929) (lf 76973800554508)) (node (lf 10671546511) (lf 1958095) (lf 3326223) (lf 98418102501424)) (node (lf 12416524453) (lf 1144037465285902542) (lf 3178845) (lf 693631317019148300))) (node (node (node (lf 112161730035853) (lf 6493974574551758274586) (lf 112161730035853) (lf 112161730035853)) (lf 134152566751396) (lf 69826438291503) (lf 8264952078723155656732)) (node (node (lf 1286173) (lf 1062939679261163556) (lf 1286173) (lf 1286173)) (lf 70922862567457) (lf 9372081034554964132026) (lf 98415820636174)) (node (lf 106113677893777) (lf 2007253) (lf 3178785) (lf 7986610236)) (node (lf 59927477755949) (lf 15772459235) (lf 3285391) (lf 792710505600253964))) (node (node (node (lf 88520417992845) (lf 792718205402873882) (lf 88520417992845) (lf 88520417992845)) (lf 12953526453) (lf 16175194289) (lf 7084360466799689891884)) (node (node (lf 51131384602653) (lf 1071953475719888944) (lf 51131384602653) (lf 51131384602653)) (lf 1867988) (lf 17114816751) (lf 135800021450778)) (node (lf 55528894275619) (lf 8255152219) (lf 3424567) (lf 135805524607056)) (node (lf 1062946280693858444) (lf 1876133) (lf 3539327) (lf 990868892426141708))))) (node (node (node (node (node (lf 155653) (lf 6051225688587089690638) (lf 155653) (lf 155653)) (lf 11142328850567594819598) (lf 16040911015) (lf 810733704497758236)) (node (node (lf 11879456909) (lf 84670985764890) (lf 11879456909) (lf 11879456909)) (lf 12953526425) (lf 2007219) (lf 8264979109117012951084)) (node (node (lf 88521223397517) (lf 96765613834288) (lf 88521223397517) (lf 88521223397517)) (lf 1468229559387799558) (lf 70927023841401) (lf 806234503990509600)) (node (lf 88255274414894044227608610) (lf 16846135515) (lf 3522875) (lf 8590909520))) (node (node (node (lf 122887) (lf 738668408241160206) (lf 122887) (lf 122887)) (lf 35737416622121) (lf 7449976939) (lf 1135006071808557108)) (node (node (lf 2080579607) (lf 792721500716531744) (lf 2080579607) (lf 2080579607)) (lf 35738221977629) (lf 16980549813) (lf 1144050660901109880)) (node (node (lf 10551816850933027094542) (lf 130850474541116) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1679501) (lf 3178765) (lf 1112519960582537248)) (node (lf 8486285992611741450374) (lf 12839492372788973043740) (lf 3195211) (lf 8117206980551277395980))) (node (node (node (lf 1155085) (lf 990869989521752078) (lf 1155085) (lf 1155085)) (lf 1482931) (lf 1639378441399517228) (lf 138554572406908)) (node (node (lf 85231410240267290920763402) (lf 990879887542419488) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12953575599) (lf 8523849851) (lf 1112510063635562508)) (node (lf 35736342749209) (lf 14430150867) (lf 3293461) (lf 1112510066051481648)) (node (lf 1515689) (lf 1144034166482518174) (lf 3342685) (lf 8117288045344570212364))) (node (node (node (lf 9961593105864873598986) (lf 8781370839695903424538) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1515671) (lf 140203907735783) (lf 1080969474154692636)) (node (node (lf 1946378253) (lf 1071946878650286116) (lf 1946378253) (lf 1946378253)) (lf 106115288670369) (lf 70926889361469) (lf 98415821193230)) (node (lf 8265006124671490523280) (lf 15101255893) (lf 3195173) (lf 135805524607036)) (node (lf 59927477723149) (lf 15906676963) (lf 3506547) (lf 76971183144972)))) (node (node (node (node (lf 286739) (lf 8117261024846317568014) (lf 286739) (lf 286739)) (lf 16040468655) (lf 15504023721) (lf 1008892088102420508)) (node (node (lf 1204243) (lf 84670985928730) (lf 1204243) (lf 1204243)) (lf 12819325083) (lf 2056403) (lf 9298023798844391161900)) (node (node (lf 87971467575436) (lf 8781713125362212110384) (lf 87971467575436) (lf 87971467575436)) (lf 647179) (lf 70927023611969) (lf 98417028595744)) (node (lf 810742502202319010) (lf 1794203) (lf 3326269) (lf 1071977669606621276))) (node (node (node (lf 11208351879) (lf 738668412804562958) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 15906726115) (lf 1135009370343440442)) (node (node (lf 14429708439) (lf 792721503937757216) (lf 14429708439) (lf 14429708439)) (lf 95509714830349899919622172) (lf 991351) (lf 806232303625043980)) (node (node (lf 105014166282383) (lf 1071986461069115472) (lf 105014166282383) (lf 105014166282383)) (lf 1695823) (lf 3293453) (lf 98417297031204)) (node (lf 1333096279248805926) (lf 9298167940976811344028) (lf 3211601) (lf 6051225687487578062860))) (node (node (node (lf 9887652997285959254020) (lf 8707854072781503954958) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1482805) (lf 139104127393965) (lf 9297915703657241051164)) (node (node (lf 102814874558611) (lf 792723698397610020) (lf 102814874558611) (lf 102814874558611)) (lf 17114325179) (lf 17114833147) (lf 98415686975500)) (node (lf 10625612834976808796184) (lf 6241820755) (lf 3162395) (lf 1112519961656279088)) (node (lf 128655344107682) (lf 70925010313249) (lf 3195245) (lf 6493992581253686394892))) (node (node (node (lf 96217938927759) (lf 8117306067439661121562) (lf 96217938927759) (lf 96217938927759)) (lf 1564839) (lf 140203773485287) (lf 6420241643651337650206)) (node (node (lf 51129237069837) (lf 990882086565675044) (lf 51129237069837) (lf 51129237069837)) (lf 106115624206496) (lf 139104664527069) (lf 806234503587856410)) (node (lf 1351843) (lf 15101239449) (lf 3457321) (lf 120952453726259)) (node (lf 11611185293) (lf 130307497681061) (lf 3449251) (lf 76974404370444)))) (node (node (node (node (lf 1335443) (lf 6493974567954688507918) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 16711983273) (lf 837756401773658142)) (node (node (lf 10403111059) (lf 6493992592248802672672) (lf 10403111059) (lf 10403111059)) (lf 35738222026805) (lf 9224480056518695862450) (lf 8265006135112823734324)) (node (node (lf 120956816408716) (lf 129749620490300) (lf 120956816408716) (lf 120956816408716)) (lf 1794253) (lf 14167680482238421467200) (lf 135800424103968)) (node (lf 3154452519) (lf 68725987057755) (lf 3522881) (lf 1071986465699643500))) (node (node (node (lf 92369178460294) (lf 8707655914397899292686) (lf 92369178460294) (lf 92369178460294)) (lf 97318390276241) (lf 16846282987) (lf 123154966773832)) (node (node (lf 1261038684137005078) (lf 1071944679626866720) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 4362592303) (lf 2089207) (lf 1112485874379390988)) (node (node (lf 105014032031887) (lf 1062970466929311836) (lf 105014032031887) (lf 105014032031887)) (lf 909391) (lf 3244303) (lf 1062947929356861476)) (node (lf 1384615) (lf 17114603735) (lf 3342673) (lf 8117261023746805940236))) (node (node (node (lf 112160656195725) (lf 1062927585975828494) (lf 112160656195725) (lf 112160656195725)) (lf 101167217918116) (lf 9298226494919463764140) (lf 9297933718055750565916)) (node (node (lf 981886983952629915) (lf 8781442902787499622436) (lf 981886983952629915) (lf 981886983952629915)) (lf 1581121) (lf 17114816731) (lf 806234502782550030)) (node (lf 10625756967207516209176) (lf 14832804051) (lf 3293467) (lf 135801498239024)) (node (lf 26941055082509) (lf 1843361) (lf 3342701) (lf 8707601870102859120652))) (node (node (node (lf 927837191354318991) (lf 792718202181648410) (lf 927837191354318991) (lf 927837191354318991)) (lf 3825639465) (lf 9372026984762365821102) (lf 1080958479843557416)) (node (node (lf 6241394717) (lf 96762392444976) (lf 6241394717) (lf 6241394717)) (lf 15302557900) (lf 139104597410012) (lf 98416625942554)) (node (lf 1351717) (lf 136354475983000) (lf 3309873) (lf 129749620490291)) (node (lf 130304007577765) (lf 15906676901) (lf 3359103) (lf 76974404534284)))) (node (node (node (node (lf 303109) (lf 8707583856803861233678) (lf 303109) (lf 303109)) (lf 131403384938639) (lf 136354878750888) (lf 837768496401563700)) (node (node (lf 10182981046451145162756) (lf 8707601881097975398432) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 33539064504365) (lf 16712114389) (lf 1117024661869101120)) (node (node (lf 18144022421519) (lf 1071977664975962172) (lf 18144022421519) (lf 18144022421519)) (lf 1925339) (lf 3260675) (lf 1112510064977739808)) (node (lf 11342766215) (lf 68725987057693) (lf 3227975) (lf 6051171644292049518604))) (node (node (node (lf 11275534480) (lf 990869989521588238) (lf 11275534480) (lf 11275534480)) (lf 8855301943827497287824) (lf 1941613) (lf 1035951069262037088)) (node (node (lf 1319065) (lf 1071944679627030560) (lf 1319065) (lf 1319065)) (lf 4228341791) (lf 1693423836756623476) (lf 135799081926668)) (node (lf 12819095695) (lf 1695887) (lf 3178773) (lf 135801497845808)) (node (lf 12416524453) (lf 1008926177661403294) (lf 3195229) (lf 6051252709085342334988))) (node (node (node (lf 1171471) (lf 720660606801412122) (lf 1171471) (lf 1171471)) (lf 93696104730989123072213014) (lf 13503584176538450182222) (lf 1080962877084827676)) (node (node (lf 2214830107) (lf 1071946878650122276) (lf 2214830107) (lf 2214830107)) (lf 70922862469153) (lf 2072701) (lf 98415820800014)) (node (lf 123708011454621) (lf 16443482325) (lf 3211553) (lf 16576544828)) (node (lf 59926672416781) (lf 1053968771944571042) (lf 3309935) (lf 8117360102938608271372))) (node (node (node (lf 10805715087) (lf 84667764539418) (lf 10805715087) (lf 10805715087)) (lf 12416622761) (lf 16175177905) (lf 8264952087519248678956)) (node (node (lf 4093878285) (lf 96765613670448) (lf 4093878285) (lf 4093878285)) (lf 15302557900) (lf 140204578824383) (lf 990890334647713818)) (node (lf 29140078370853) (lf 6241869851) (lf 3506487) (lf 130853897093200)) (node (lf 1433647) (lf 134706081079461) (lf 3211649) (lf 8781713105571002810380))))) (node (node (node (node (node (lf 286725) (lf 6493947546356924235790) (lf 286725) (lf 286725)) (lf 11879702695) (lf 1108016365720846502) (lf 837755302262030364)) (node (node (lf 97317584773261) (lf 990876586591518746) (lf 97317584773261) (lf 97317584773261)) (lf 12416524441) (lf 2056439) (lf 9297996777246626889772)) (node (node (lf 121506840682651) (lf 8707854091473201627184) (lf 121506840682651) (lf 121506840682651)) (lf 22012362825) (lf 70927023841377) (lf 806241101060374560)) (node (lf 88255274378863047984037892) (lf 14832853147) (lf 3244349) (lf 16576938064))) (node (node (node (lf 1171591) (lf 738668409583337486) (lf 1171591) (lf 1171591)) (lf 1369121227842879528) (lf 7315742819) (lf 864793392700719162)) (node (node (lf 10671562903) (lf 8117360113933724549152) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 16443547861) (lf 1144052859924365436)) (node (node (lf 88521357615255) (lf 1062970465587003472) (lf 88521357615255) (lf 88521357615255)) (lf 15906611405) (lf 3195149) (lf 98417029152800)) (node (lf 1384489) (lf 12839492374438441811996) (lf 3260747) (lf 8707502790911056789516))) (node (node (node (lf 1206980094170578948) (lf 1062927584633421838) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1532083) (lf 13429788191944845590572) (lf 6346391615862070296604)) (node (node (lf 85232590831888008332066826) (lf 8781713116566119088160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575583) (lf 8389615707) (lf 1062947927746248716)) (node (lf 53330676293663) (lf 14698586323) (lf 3326229) (lf 1062947930162167856)) (node (lf 102266259734690) (lf 1843297) (lf 3318163) (lf 8707583855704349605900))) (node (node (node (lf 81605370723245044522893318) (lf 720660611364814874) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1564851) (lf 132507192058031) (lf 9298023790048298139676)) (node (node (lf 4093878299) (lf 90168544067620) (lf 4093878299) (lf 4093878299)) (lf 869299194036617376) (lf 68726792364093) (lf 720660606197432346)) (node (lf 1335331) (lf 16711868629) (lf 3227941) (lf 130853897093180)) (node (lf 11879686309) (lf 1876195) (lf 3539315) (lf 990868890009960460)))) (node (node (node (node (lf 9518673074317735018500) (lf 8707556835206096961550) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 131404458762415) (lf 16712081639) (lf 1134992877669023772)) (node (node (lf 221203) (lf 8707854079378573721626) (lf 221203) (lf 221203)) (lf 16845889723) (lf 2056371) (lf 8412724198492798189612)) (node (node (lf 990879889489084556) (lf 1062946277673500720) (lf 990879889489084556) (lf 990879889489084556)) (lf 876635) (lf 70926889590849) (lf 135800423940128)) (node (lf 1026915284316102818) (lf 14698569883) (lf 3350935) (lf 1112519964609069148))) (node (node (node (lf 10268844167) (lf 792711603769704462) (lf 10268844167) (lf 10268844167)) (lf 132504104607919) (lf 16846266603) (lf 1008911879311720512)) (node (node (lf 7895918115861830975622) (lf 87966299422752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 95509714816837451367415836) (lf 1040503) (lf 1112477078286237708)) (node (node (lf 10805829775) (lf 129750962896976) (lf 10805829775) (lf 10805829775)) (lf 663631) (lf 3326221) (lf 98417297195044)) (node (lf 11342766245) (lf 9298167940976811278492) (lf 3244369) (lf 6493947545257412608012))) (node (node (node (lf 95118293082253) (lf 8781641049076476379150) (lf 95118293082253) (lf 95118293082253)) (lf 3825639461) (lf 9298240007368016167084) (lf 6641602571436743295004)) (node (node (lf 102815008776339) (lf 792723699739787300) (lf 102815008776339) (lf 102815008776339)) (lf 12819226783) (lf 16980599019) (lf 135799082319884)) (node (lf 10625756950164884652056) (lf 1531287651155091538) (lf 3195163) (lf 96765613596720)) (node (lf 128655344124066) (lf 70925010214945) (lf 3244397) (lf 738667308729532428))) (node (node (node (lf 783713206245908614) (lf 8707601877799440515098) (lf 783713206245908614) (lf 783713206245908614)) (lf 1368215) (lf 140203773452463) (lf 6641602572536254922782)) (node (node (lf 51131384569883) (lf 8781713118765142343716) (lf 51131384569883) (lf 51131384569883)) (lf 869299194036617376) (lf 139105000128748) (lf 1112479278249050138)) (node (lf 15235063971) (lf 16711852185) (lf 3440943) (lf 120958292295760)) (node (lf 15906218149) (lf 15369789605) (lf 3187075) (lf 990868890010124300)))) (node (node (node (node (lf 10872832134) (lf 720654009731645454) (lf 10872832134) (lf 10872832134)) (lf 12819226767) (lf 136355549855972) (lf 864785696119324716)) (node (node (lf 14161240211) (lf 738678303845810208) (lf 14161240211) (lf 14161240211)) (lf 35738222026797) (lf 8389599349) (lf 9298023803242437673012)) (node (node (lf 120957017759884) (lf 130849266335804) (lf 120957017759884) (lf 120957017759884)) (lf 1925325) (lf 3162371) (lf 990879885126164512)) (node (lf 6912548903) (lf 53332555816989) (lf 3547567) (lf 1112519965682810988))) (node (node (node (lf 10201727110) (lf 8781442890692871716878) (lf 10201727110) (lf 10201727110)) (lf 132504104607917) (lf 1958123) (lf 16107307080)) (node (node (lf 10805780631) (lf 87969520648224) (lf 10805780631) (lf 10805780631)) (lf 4362592287) (lf 2023655) (lf 98415686418444)) (node (node (lf 10671579279) (lf 1071977666184069212) (lf 10671579279) (lf 10671579279)) (lf 647183) (lf 3260687) (lf 98418102337584)) (node (lf 11879653541) (lf 17114521807) (lf 3490133) (lf 8707556834106585333772))) (node (node (node (lf 112161729937549) (lf 1071934785230585870) (lf 112161729937549) (lf 112161729937549)) (lf 134152768102578) (lf 9298240007367613317292) (lf 7084333436405832597532)) (node (node (lf 981886983818403986) (lf 792723702961012772) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221944865) (lf 17114816699) (lf 806241099852414990)) (node (lf 88521357631633) (lf 1810645) (lf 3326235) (lf 5369200691)) (node (lf 59926672416805) (lf 15101304993) (lf 3162479) (lf 8781388846397831544844))) (node (node (node (lf 927837191354310790) (lf 8707655920994969059354) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362543145) (lf 9372022478413690945710) (lf 7084333445201925619756)) (node (node (lf 33537319477261) (lf 990888681219260464) (lf 33537319477261) (lf 33537319477261)) (lf 1736908) (lf 2089087) (lf 135800021286938)) (node (lf 29139809902627) (lf 136354475966616) (lf 3326257) (lf 129754385449040)) (node (lf 130304007577741) (lf 2007269) (lf 3383707) (lf 8707854071681992327180)))) (node (node (node (node (lf 1105927) (lf 8781370833098833657870) (lf 1105927) (lf 1105927)) (lf 131404458745999) (lf 136355549855912) (lf 864790094165835828)) (node (node (lf 10182981059645553180690) (lf 8781388857392947822624) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 33539064504349) (lf 16712114357) (lf 1135039060378615872)) (node (node (lf 34636831121423) (lf 120954869743676) (lf 34636831121423) (lf 34636831121423)) (lf 128657491869900) (lf 3326211) (lf 1062947929088426016)) (node (lf 15503515811) (lf 12839492374438441861204) (lf 3342663) (lf 6493893502061884063756))) (node (node (node (lf 106507) (lf 1062927584633257998) (lf 106507) (lf 106507)) (lf 483379) (lf 68726792478821) (lf 1135030261064368224)) (node (node (lf 1515673) (lf 87969520812064) (lf 1515673) (lf 1515673)) (lf 8523341883) (lf 2040053) (lf 990868890009886732)) (node (lf 7010483411371519295630) (lf 16040714383) (lf 3195157) (lf 990888681219186736)) (node (lf 1384613) (lf 1144037465285902494) (lf 3244381) (lf 6493974566855176880140))) (node (node (node (lf 9961448981879698046982) (lf 720660608143589402) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1515699) (lf 13503516619794991923246) (lf 9297969746852769595420)) (node (node (lf 18143888236557) (lf 90168543903780) (lf 18143888236557) (lf 18143888236557)) (lf 96718788228421268288241696) (lf 68727732019293) (lf 990890333842407438)) (node (lf 8264866511433774596240) (lf 1761367) (lf 3277089) (lf 120958292295740)) (node (lf 33538124849165) (lf 1876069) (lf 3342703) (lf 8707655913298387664908))) (node (node (node (lf 11879456911) (lf 990876586591354906) (lf 11879456911) (lf 11879456911)) (lf 12416622745) (lf 132507124990128) (lf 1080962878158569516)) (node (node (lf 6241361933) (lf 990888681219424304) (lf 6241361933) (lf 6241361933)) (lf 6912925769) (lf 17114816703) (lf 1112510064575086618)) (node (lf 55528894308389) (lf 12765696388745191374874) (lf 3522871) (lf 135805658841168)) (node (lf 26941189316623) (lf 16443547813) (lf 3309953) (lf 1062926486464200716))))) (node (node (node (node (node (lf 90119) (lf 693632411967373326) (lf 90119) (lf 90119)) (lf 12819243183) (lf 16175128805) (lf 864776900026302492)) (node (node (lf 11879587985) (lf 1062934181703188506) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 2023635) (lf 8265006130714777223212)) (node (node (lf 121506572230797) (lf 8781641067768174051376) (lf 121506572230797) (lf 121506572230797)) (lf 745551) (lf 70927023841345) (lf 1112485875721568288)) (node (lf 88255274414894044026257412) (lf 1794259) (lf 3277117) (lf 1062970470351863900))) (node (node (node (lf 1237127) (lf 8117306060842591354894) (lf 1237127) (lf 1237127)) (lf 1369129474381430828) (lf 8255283307) (lf 1008908580776837178)) (node (node (lf 10268893319) (lf 8707655924293503942688) (lf 10268893319) (lf 10268893319)) (lf 68723839311901) (lf 16443547829) (lf 806222408020246540)) (node (node (lf 10805829787) (lf 1071977664975962192) (lf 10805829787) (lf 10805829787)) (lf 14832738445) (lf 3244301) (lf 135800424497184)) (node (lf 26940786663461) (lf 9298167940976811344076) (lf 3342667) (lf 639588121490604044))) (node (node (node (lf 1206988890263601156) (lf 1071934784022380558) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1466531) (lf 1639378441399468076) (lf 6420178592157042720796)) (node (node (lf 85232590957989897477251082) (lf 1062937481580478496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12819325103) (lf 8523833435) (lf 1112518859728715788)) (node (lf 53330676293661) (lf 981902380739747986) (lf 3473689) (lf 1112518862144634928)) (node (lf 128654538801314) (lf 70925010313297) (lf 3514795) (lf 8781370831999322030092))) (node (node (node (lf 87420906365063) (lf 6493992588950267789338) (lf 87420906365063) (lf 87420906365063)) (lf 1466535) (lf 140203907735759) (lf 1144000075715379228)) (node (node (lf 6241361947) (lf 8707854084876131860516) (lf 6241361947) (lf 6241361947)) (lf 106115624272048) (lf 114852675792889672658288700) (lf 806232304564568090)) (node (lf 2617548835) (lf 14430150809) (lf 3309861) (lf 12013535292)) (node (lf 11879686285) (lf 15369789605) (lf 3252619) (lf 1062926485121630220)))) (node (node (node (node (lf 1204359) (lf 693632416530776078) (lf 1204359) (lf 1204359)) (lf 131403519221903) (lf 16712081637) (lf 783713206245113886)) (node (node (lf 679955) (lf 990876589007536154) (lf 679955) (lf 679955)) (lf 16845856923) (lf 1859795) (lf 1135039059036438572)) (node (node (lf 120957017759898) (lf 1071953476928258096) (lf 120957017759898) (lf 120957017759898)) (lf 1486246157188972554) (lf 70926889394241) (lf 98417028759584)) (node (lf 1026919682362613922) (lf 16846119067) (lf 3375425) (lf 120958292590684))) (node (node (node (lf 11342585991) (lf 792711605111881742) (lf 11342585991) (lf 11342585991)) (lf 132503030849681) (lf 1941739) (lf 131954281414720)) (node (node (lf 1253401) (lf 990879885126238240) (lf 1253401) (lf 1253401)) (lf 95509714830349899516968988) (lf 974951) (lf 1112479277309526028)) (node (node (lf 12819112095) (lf 130850474541136) (lf 12819112095) (lf 12819112095)) (lf 7449747535) (lf 3162383) (lf 990890335318802468)) (node (lf 11342766245) (lf 9298154428528259072156) (lf 3260753) (lf 693631312455745548))) (node (node (node (lf 112711552868493) (lf 990869991937769486) (lf 112711552868493) (lf 112711552868493)) (lf 4094074917) (lf 8855504637150434525356) (lf 7084324429206577840156)) (node (node (lf 120409073901723) (lf 8117360116132747804708) (lf 120409073901723) (lf 120409073901723)) (lf 17114325167) (lf 16980598971) (lf 806229005224329230)) (node (lf 10625756967207516225564) (lf 14832804051) (lf 3244315) (lf 98418102894640)) (node (lf 1417261) (lf 1843421) (lf 3260781) (lf 738667310071709708))) (node (node (node (lf 927828394321764486) (lf 8781388854094412939290) (lf 927828394321764486) (lf 927828394321764486)) (lf 9076653869361316282518) (lf 9372026984762366017742) (lf 7084360459103108497438)) (node (node (lf 2214830093) (lf 1062939680603734052) (lf 2214830093) (lf 2214830093)) (lf 106115221553312) (lf 139105000063196) (lf 806241100657721370)) (node (lf 1368227) (lf 123159665344664) (lf 3178801) (lf 120954265763920)) (node (lf 15906218125) (lf 16443613413) (lf 3219847) (lf 1062926485121794060)))) (node (node (node (node (lf 106501) (lf 720654011073822734) (lf 106501) (lf 106501)) (lf 16040583343) (lf 1117024664420122792) (lf 131952939237420)) (node (node (lf 5704687635) (lf 738678305187987488) (lf 5704687635) (lf 5704687635)) (lf 35738222026781) (lf 8389566565) (lf 1135039059573309492)) (node (node (lf 1302559) (lf 8590590012) (lf 1302559) (lf 1302559)) (lf 1794255) (lf 3195139) (lf 990890335050367008)) (node (lf 3154436131) (lf 68725718605853) (lf 3162439) (lf 129754385612908))) (node (node (node (lf 11275468934) (lf 792711608333107214) (lf 11275468934) (lf 11275468934)) (lf 132503030833297) (lf 1925347) (lf 1008923973939626070)) (node (node (lf 1253527) (lf 990879885126402080) (lf 1253527) (lf 1253527)) (lf 8523358271) (lf 2023639) (lf 98415686582284)) (node (node (lf 12819095707) (lf 1071986462277091436) (lf 12819095707) (lf 12819095707)) (lf 7449731087) (lf 3293455) (lf 135801497681968)) (node (lf 11879653541) (lf 17114521759) (lf 3490139) (lf 8781343810401557757964))) (node (node (node (lf 918828892453732493) (lf 6051252716781923729434) (lf 918828892453732493) (lf 918828892453732493)) (lf 1098979476296319140) (lf 1957999) (lf 7084360458003596869660)) (node (node (lf 981886983952621714) (lf 90165322678308) (lf 981886983952621714) (lf 981886983952621714)) (lf 70922862567473) (lf 16846119099) (lf 1112485874513608718)) (node (lf 106113677893785) (lf 16443482325) (lf 3490079) (lf 12013142076)) (node (lf 33538393350157) (lf 15504023779) (lf 3211631) (lf 792710504258076684))) (node (node (node (lf 9731956877) (lf 8781442897289941483546) (lf 9731956877) (lf 9731956877)) (lf 3825541145) (lf 16175194349) (lf 6862999537914772619308)) (node (node (lf 51129505521677) (lf 1062946276330930224) (lf 51129505521677) (lf 51129505521677)) (lf 1867980) (lf 14093889002893577470014) (lf 98416626106394)) (node (lf 55528088969251) (lf 1794139) (lf 3359031) (lf 129750358917200)) (node (lf 130303739076749) (lf 16443547813) (lf 3441023) (lf 8781641047976964751372)))) (node (node (node (node (lf 1543626759) (lf 720654014295048206) (lf 1543626759) (lf 1543626759)) (lf 8781505959783715618958) (lf 136355549839528) (lf 1008905282241953844)) (node (node (lf 10182981059645553131524) (lf 738678308409212960) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 68723570860085) (lf 16980549861) (lf 1144046259633373248)) (node (node (lf 17044242358287) (lf 1071986461069115452) (lf 17044242358287) (lf 17044242358287)) (lf 1810637) (lf 3514795) (lf 1112518861070893088)) (node (lf 15503581351) (lf 12839366271999406669852) (lf 3375433) (lf 639588116927201292))) (node (node (node (lf 122891) (lf 1071934784022216718) (lf 122891) (lf 122891)) (lf 417827) (lf 1639378441399517284) (lf 131956831551590)) (node (node (lf 1269787) (lf 8707854082677108604960) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 2039993) (lf 990890333708189708)) (node (lf 1318945) (lf 184724396580942) (lf 3227925) (lf 990890336124108848)) (node (lf 12416589993) (lf 1144037465285836958) (lf 3277149) (lf 720652910220017676))) (node (node (node (lf 9961593097067773902854) (lf 8117288053041151606810) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1564857) (lf 13503584176538449985582) (lf 8264979100320919928860)) (node (node (lf 33537319477275) (lf 990882084149657636) (lf 33537319477275) (lf 33537319477275)) (lf 96718788228421268019740704) (lf 70926889492573) (lf 1112510063769780238)) (node (lf 8265006124671624773784) (lf 1761491) (lf 3326241) (lf 135804450734140)) (node (lf 59927477723173) (lf 59930162520101) (lf 3482023) (lf 8781442889593360089100))) (node (node (node (lf 97317584773263) (lf 1062934181703024666) (lf 97317584773263) (lf 97317584773263)) (lf 16711622837) (lf 111830139851395718072385586) (lf 9297969755648862617644)) (node (node (lf 6241624093) (lf 1062946276331094064) (lf 6241624093) (lf 6241624093)) (lf 1468220762757857286) (lf 17114718399) (lf 1062947928685772826)) (node (lf 55528088969221) (lf 1810651) (lf 3440955) (lf 8590590003)) (node (lf 34637904994319) (lf 1892455) (lf 711654512695427100) (lf 1071933685718958092))))))
set_option maxRecDepth 524288 in
private def p18792 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9cc42184e501f2132a139c49f065a04d413980df01f22212139c49f026a045c19589b503b20ccc1968309124e139422185c90bda152c139449f83b20cd41968309060e03c424f884309ca132e22185cf0bb216fc1d083cb1091127e19589a688d700440c6427783b2024419a832d061222dc40b84e5088617242e785ed0bb2152c2c38277022e04d442e80ed12dd09de196833311760cd440b8091116e0cac07f827705560a1c15cc219086a276213bc32d047b0b5c45e40c781220cd4196830b0612031c3d08843130e2112063c32d066a024413b82d506660cac11e832d01220cd413b83330612076415c8117026a031c27284430b9217442f685c50a9614ac4f540c78ede1dac3f680c711090ae6196833301220ae4230c32b043226a220bc5c70aad0ae61858309124e261c3f8427786160c2445c88b7130e1f02048c3cf0121052e06f87b081230ccc19a832d0656052c048884706fe0c9c4d640918296024419683331256080e19589b481230dfc0a5822105d6076404880f1040509ce199832d12de2222101c2d5064e088410189ed08f9080e31786630d1102460ec814b04420bac199832d06560c2445e88bb09c20b5c22185c90b96173c2f685ef0bb2152c2b885fb0b0e080c08b813510ba0cb43888229044e0394048420386fe0c9c1df84f50a2612e41bf83bf0452069418e846108d61a7420b849f0995052e19a832d0612052c3d08845102e21240ed84e11302267a0a5c333066a0cb4195837f02960b54101823d8ee61ddc3f781d7133e14ac2e28573044e07ec4d48117026a031c443420385aa0ccc19a832d0612076413b8117026a15b427084430b92172c2e785d10bda17bc2ec85c50a9615c42c3852b133e08a411386b90f62037c048c19306660cd4185830705560abc11e82730572031404882028adb1fcc3c1877f018e222a13bc1d905aa0884199832d06560c244d483bf03f609dc270844308d3172c2f789b684ef0bac497878108d227720a5c309117222f43e081d909c2110c2e885c50a5603ec1858048818f037c16a830b060e075c4cf852b0a4614942e285ed0bde15cc2a5855b044e08a406280c70296064c15c809104ee080e12d856d040527b619589ac8cc7013433149eb933e1ec406f896e93d30f7422049e78b9617bc2d549e583f6089a4eec68903f2086421a816b039a26a4239813512710d4e18f83528a7b17bc29e435386a60e9a1adc28705510d4e1ad835313b914fe2f3853e93c705ac0c749e1887210dc249497586fe25d24efc02500ee00da2afc58d0abd277618e89db886610c424949d9839a004403a49d7850e07324eac0110399132e1bf84cb077d274e1c580d293a305c40e649cf89fe0efa0dcc0b9037200ea4e6c37f0639272e2778668936326c422149c982d607124e3c5cb0885271614082e693870c2c18385c90ba217b42e2854b0a560314001804a93830d241d149ab82d626aa4dfc38b01ad26f62ec85868a5b1634296496f86160c1c4b749bb86aa0ea24cfc30b133d26e60f580588abb17642ae49b78ae2089a4dac02500ee25fa4d8c30b060e26c24c8c435039a26440e445bb8bde16ea4d9c43508e526c62e485ed0a9625ba4d7c079043201ca4d6c435063926ae0f5818a9353009403a44a187a20c9c084837f077e0ea41d684f9094213b24d3c02500ee01ba4d2c32307f20bda4d1c02500f601ba4d0c4350399267e07a8048933b0e2c068499b8d1601343184999861226224cbc4b709660f0a4cac4b709660ee24c9c0470a4617b42a580e312dd17c606e897b011a17c22a8c5d90aa126460b581f8931f263c40c813510bd263e0968127101526360b581cc931705ac0c649899302011a4c3c4e503c6040449ec443127a01224c2c4670b81260e12482470029260649e8442829302bc0a48039034a08a24bfc21900e125f62e2857292f700f400b80ef008925e600b804b127a1102233c5c50ba10f061918058877b0f0418b83bc88c3119c230831c92ef090c13e825492eb0f441d645a78b4e0c3a4b9c52d0b1a16ca4b8c5310beb17bc2e5426384c6097c09e45f38bea17ca0adc15b05d525be04680c492db0d5417a45f1818a17a64a0852284db09b409e45938b2616542f843e387c6124a2efc0bb02bd16461a784928aef03fc3d9456b8bd617a212cc24304b1132e26584ec8ad3090c13c82548a4314842bb825a8a9316442f585688a8f09dc0d580b30ad6177c2a3451f8a3e15224b5c2450966135424942578486095a144c23d0511252e21786a382d6071a350c169034515062ec854089e70e1406842538486094a277c4f3090213ba2c7c4a109e10bbe12d894b0b1d0bae177825f05d51a6e34d86a10a0e1a8a4b4c1f7065201522b6c56d0bd615e24b3c32300a925960f8805492c700640e9804712c308944afc5250bde15c24aec3a10a52256e2ec85be92b30d1424945678b8a159a4abc387092525560118953840201824a8c38b0639011e01e804680c300fc030494f802225360e0803685db0a0c17645978bda165a4a5c5f50aed25260118060928f06f401b49458a4614be2f6852e928702d413749418bda152a49fc54d0bde14c249ec5d10b8a14aa49dc5270acb179c2b249398596135414844bb867a01d2236c32305ed06fe259846d033e10120d8c1bf036209ba255c4ab0975) (ReplayFast.packedGroup 6 0x80402480630a6217d42bd83970885065607e8809084600f42f185c9032a01224bac12710f52026211803d0a46178e09385e310f5065621181cf03c2235c0da816b031a0f741a9843e82bb244c48a820f12221d543ac815d11e6076c0ca82b581fa01220cac20103b6108c295852308ce25f42ed852f0886089411385eb08ba018403184df09ba065415a827509ee007c28d85f682bb0f4c0ae45e386f615e2170c37b011a03220aec15d122906de27a845a82bb244c107891102ba03640db8049010e1d5c3ad81cf03c2235c0da816b03160634253897702c200cc17089b4836f108c2958467036e06e61a98442836f078446b81b7010e06e44ec4593825a20e2107c593022e178c10783070bfb049c2e2887a8b27083c2c9883900ff01fc04888f28b270cd410744f383b625e21f3c1cf03c2202446b434387ce10041ed415d810e02ec0ae417982f21452107c343107204b41ea85e312f20d0c41c89b70bc6083c48984f3122a0cf44d144f38a56119c1c8813f0846110c22084db092e164c0fd85fd09e60e1400783ad062201d22c9c5db12fa089c112845f056e09d428384c305ba139e2c984e68bfb07ec1bf833b077e25d403a8663062a27521a1c5e312f20d0c08b85230a5e17f24e6c4030345264e298852512f3005c02343439226083c2f189b7068624542eec339086a0c7c4e6434386fe0f44211820106860efc27a85eb0bae177429285390be3011c000806086870c442f88975068614c22fec02300bd17ee0de80388be30ce448a85ef840225222f6c00900bd17ae211820108bd1786291852f00c1083e10788f30122178441c85e7825a179619d89a28bc3083c2f1810507a200f400b887b011a0364025852311e60dfc29780231292145402f81fb0402059408b85e112290ae6186842301922454143833d0571178619c85a113420efc26a8574841f08844db407f865601fc039820f0bc1178e48981db136d178619989148bab01042f845c7807a25e22e2c0171325168619c89ce89ef12b427b40c38082030a064c0410191031602080c480c700fc031405d807e0172032c03f00c9017e01f805e808b00f40224049807a0122025c03d0095165619d85fa8b0716542c1458d8bd6168228dc5eb0a3514762c6851c8b1716342c545558b1a15522a2c58d0a8914e62c685388af717bc2bd45178bde145a2b1c5ef0ac50df62e3837c8b6b171c2da45b78b8a17f22c4c5c50b1114662f385188b37179c2cd45798bda15e228ac5ed0a2916962f685d488ff179423f45a38bc611fa2d0c5e108fd0df62db837c861f1694187457b8b460c3a2bcc5a1061d096e2bd825a8a3715e412d400d8a36003228bc5170019147628e800c8a33146400645158a2a00324a4c335007e2522280c4b30a0109561218254880b12d4202477f867a1dfa4a5c1ed1295264e01e899293bb079435149d98eae073c0b5818d0316129c12a49d183ca06324ddc1b703191dce1ea89ba87070e0c3b949bb863e26ea2edc5c50bb5271e1f283f5092508260f2820902d60714351831908720a4403949c3867601ba02bc085064e015a4dbc93d11e526d6171823a933f133c0e5423b804e267a106c2e1041a08ea4d8c1a507fe106202bc1e700ad25be040896e933f00a4137499b8846117a4c6c3dd088d25be193810900a524f6043893c901305ac404495f820a13ca49ec0bb1273070401d4809886a082c0e34783837609ba3bfc02b043601c23bbc13104dd1dce1c084928297070c13740e981d203d40a540e98f8203a442e457d84b616542be476f8ca60564345454d8bde15323b5c43713a10f5e20f841d07ae1012388c31f12d917ee1c581350bf51ae635c87bf0f5e03843f246b98d72037407b887c8d7322bc075885a8a4b17bc29246898eba1d7c1374663848a24e22fdc0d1001e01ba2ecc95f044d174610a826e8523091416482908b7f16fc07a80df01f21eca2e5c219097516fe2df810101da1ea22dfc7c301d2217a2c3c3cb074115d612282908ae7086421a81c688c3138427288c2868717bc26d89c686170b5411342d38872124a048c2d301220cb41958335068620e2169c091066a0cb4230884505a6049c40480e5065a0cd40938809022e0764184830b108613944d8430b865a0cd418581271012045c0ec8309064e04244ba84db13610c2e0938809022e076418487a11386110c270884885a70ccc19a832d08c2211c048832b05a603ec3d084a101fe210a169c335065a118442281d90666211c048832b06120c1c18587a10942210c27284430b9e17642c385bf07420f14040857505a615ca2bac0bb02c115ce15582af050e10d42b6824f104915c60f589668adb07ac265c16b03950c2e0ec830b0612132c4244557886a0722230c4610121152e07d80ff0fd9144e2c685748997138449e446186560d0e09689a284070d0c24940c7815e0262048c0c7065a024419a88390666080c48a40c7865a024445687e301de0cb404887e31226076c1998915066a20e41858309009214ac2e285d10886118408b80c7093f24441a9c4df122d09de21a898c818f0c240ed88ad0616012429585c50ba2110c26d85250bde156c3ad875706560dfc48b82db029e0f141a94091818e0ccc19a832d0656024442289b5125509ce4cd86648123031c0488335065a0c2418381d904ee)) (q (ReplayFast.packedGroup 6 0x1c4448880f7008a148c2978023128a21ec1c5833500be045c058811501a61d5c3ad832105ee0bd41f4828f061d065e1bd811904a20312058c7e3002e02c208ec011031d046e4ed81848163244c0068711022a068c45687e3122203dc02285230a5e252401e8023128a21ec1c5833500be045c068808b0a2a065c08e811b0a4e14fc3aa8759060a167c29080b10132026c126834911ae08ce1fc82f88347003445687e30e2224444a2887b004603dc02285230a5e0e2c19a805f022e03440498013001e034c4a481fb0b2e016c17f83010c120d741ff80890346245422c866705160a3c28041a38eae1d6c1f383390ca20f0c11982cb034627524ebc473080e11d24eac1b104de02f401c49d18aba14d24e7c3f105e52706046809a868f0d7c1a3494580460cd408c80dd00be251402249b7884611024dac16b13a126be211843e9347004c0e3497f8a4a25ea4bac435030925460e381cb03320b1c10f493f865224fa4a1c08100a507de19481f700b124fe0f780588a83150429445f983a6011a2f2c17107b505e60bc809e8bc7073c4c5459d811603422c9c205038d160616182e68afb0cf44bf45618856124a2a9c4a704b1147e0c5818d07f6095228ec1fb07fe11c2216c42d08560c3a26bc21903991286190831c88ff09fc12a443d885e07a40e3438d871a124a213c329010210960f7805487df0bdc17a83ef06390a460f6816b037a0a42006c00d08330c841f882f6882f25144a4407f885e07a403f43ef87120fa418743e3895209521a5c3ef07c50c3e1a8835909250af60fd8948817302e44a1429187e60632138c47b07e6113a12dc2c70ae901fe190847b07e2113a019c1bd0065003612d8839025a01fc006425b866a00320ffc30f0aa2057604680e701890036006815d0b2507f626b829082bb05743f1808102ba1f8c404800d0bc607f408b815d0fc607fc011811704a3154429a805e83ff036408182bd10f507f61bd8974835314c402f412389be111a03cc00f0069003603c815d0fc6003441c833d135d0036006815d0fc60c8c0918079086a039c0d441b982ca26820d4c18510f5069e17b82f506a212941f28492830b0ce44a8417586720c72006c15d0fc60034090c081101102ce030853712fa0892006c02302ba1f8c040896703d6235c03c81230646160447981cf020621ec48987570eaa1d643ad81b9001a02ca05ac01b034d02ce2138425011a0dec0c280b3018a24fc03240b382ce059400d808d06f604fc08f8121016a03242a9854f0ace14fc0ba80b3034f062404f83dd06920bea059c53f00360934128857d04b611fc28f834b0166026a0bac167003606a40ba825b082e026205ac287051226842bf82170426146c138823b04de02d401a4185884e006c046837b007e147428a85170b8615842988065023e04842f281a7030a0f7421e89c105f500360ae87e300f210d448981b9084e02044b381eb11ae006c2c088f3039e040c43d808d02460dec01f87550eb207ec0ff81fd094216742e184190bf2059400685e50aa2047c06245f9867210d44d086630b19179600d808d0a2a00342b0855105c20a242bf851b049a06a40c041b982ba1f8c0408967039e040c43d812306f600fc0dc458389be110a2c0c15d010a1f8a250c08d0aaa1474170816513ad048e03c815d0fc6048c48842bd811a0312091c339094101e615e883902ba1f8c03c812301b2269c188805282470af441c815d0fc601e409188088a8b104426ec0bb0075048e2f282bd107205743f180791226160c4888915084604fc081887b00820dec04685a70aaa032409180c4882f147c0594123884615e42e4844107ba110c26e82bb0b4e1514191896705f60d2414481eb0b02235c20b801b0136028c09145e582ba1f8c15e883900f217922c1c15d12de1f8a042c0850bf90af60ae87e30b060af406c88088b07057404087e2857b0af40ae88090fc50af60ae87e3122624542f189a311e617e4081887b04020af2264c5450ba50af61bd803f084615ec2d385790bae15542e4845f05c2110c26482bd09be0a242c184f68bf305743f180810bf1268e2f1815d0fc602142fc89a303ce01424d1c15d0fc6244c01f8423020621ec1bd81b98af217240dc891290130c8c02945fd83ce259a2fcc15d0fc617960e789668bc705743f1896f12210d0e0b6834282bb057441c812d02ba179441c458d88ea0ef41ff835386ba0c0a107c33b00e506560fd807482bb083c488891302ba0cdc48a83e7056a0c2419b891507ce06520aec20f1222244c0ae83e706a60ad42918913041e24441f38117007a178c18685fc86a7244c0ae83e7041e24441a982b48b07160c2fc43e783b60f9c4794353841e244407e835287fb110c1d0c30d07410d4e1a988f31226076c294895b0a56119c107891107fa127e223844307ba0c341d1849986920be21fec913041e127a1cbc3ed07fa124a1a9c15d041e244448980fd12220f9c0ca8427084a0c341a9839710f50d4e294895b07ce148c4a0852b08ce1d543ac85c505c20484144857f06a6111c1d18499069616321cbc023072d10661e2835307410e5e29185970a56119c3ab875b06720f4c1c583bb0b420d7448b84df088e0f741b08479036210641ff8302832b14ac23381b882bb083c4888913007a2454211815d022e20240ca88f303b6) (ReplayFast.packedGroup 6 0xac4191841905ee069c27784110826130414686290c82190c1448495095615ac2bf400f801e00345108107123a013c49080d90ed21d9c4d283230eb60bdc1ac835111ba0d241ee811b124617dc2d58a1f039e075402a808311f5013e22c8841001e040c45a81f511f60ca4083891d066a008c0068a030b5214bc2f989751245003e006800f0e222472007c4591082287445a83c906620cfc2d4852f009e23ec22c88410662003c4aa8922809f079c0418050801f14bc21a838b08b2210419887690ece008c4a4805f03f6045c06980d10516003c0098093038e25d40a5804f006d04c6217813088ff127423f4271885e09c20d5c1ab0279270606d89c09443041c081891d079222d250fc5bb0bea0e7c18684408ee70e14082877283fb10bc0e340cf819e07f250ec13f024222d250dc1d300951ae61b083ba8a0f082c28345bf8b7e1ae24fbc4a912ed258619b8960927716c419f45e99276061a0afc3d102bd146e1bd89f70bd20122010c9730091007e00f80210a350ba616282e884ff023404f425784fe127412b4569895215a250cc3c5067d06661668198942f067c10f4285850a09ba50ac06314271d5c1134a1181ee0122507c3c5077d1a2e4a483c70d1528361128275044d282e0e8830a9413041c02c45f9803217e2503c3c713e92816298854d02b9280e1e4833e940309f412949ff886a11d24b0c96100c127f614581c493f70c540e549f992fe16aa4b0c5370bb6117a2e2c24f0c45156e4b080488ab30dec2e243078a6201762928454801304640a7855b0ab21534297806300ba0c1c00480c4824b024c09280d0835b09ec1294169835a05a40c549f781d603121fdc3fb07d6124a4fac54908a927ce272842311ad17de197833e899707b426544f78bee13da4f8c2d5045127be1bd80e101890bce1aa82f293db076c023499983b626624f5c22d017205823adc32305e908e611c89c48d171d6c19f428385060ba2342c24f0c051a0607d81dd00950bce18f82f28aa30e5c17d40c9811a005c2a880c88cf3093c394467785661f72152c2a50d1619fc1498684854b0a94340829f0cf10a9614c82a50ced276e331847293b30cc403049d58426085c13749bb87ca10042f245518aa214a402549a78952095a46cc1e303c2232a159c2b311ee077446842b383ae074c46c422383a21f4a0d5c2cd059226820c9c2b30446064c0d5438386ae0e0a4c0c1db03aa07643e6496d86360c5c237c4b5096611ba4a9c2270eae252248ac9490dc1244e11d80389223108c197857891e7076c22143b1810200d21d5c3ab06260ec215cc0dd03b60122054c0a90571066601a80370332182246bc981009522b61c58127077505761bd815c90f707bc41cc42f0395170e1cf883902b9162e2c585c2907315542e1454992e60cfa22ac01701fa01120d5c275035507d619481f4889b113418a8454835706ac2a482de8257087409580728a0f10d44ee42dd8a0e0adc16e417586fe05d23f1c16b07f226ea3bbc01903c2011a2b0c5790b92110a266c0f70089113e22a844f099a15823adc5390b6506a604681a88eb325cc02247578a5e15ba3aac52f0c6d02c60078038801b02c400688ad01e61c4448844d7886a135a333c3f108d919461ee846c884b0ca421243e987120fa2322c389070e0d2a31dc389063918de011833500bd18ce0128077006e00d405b814b067604ec4d345f3866e254a216c4df07960e9215cc0a5006902c6058800d06460ae4216807700a61164087459f8c6618dc17e863a88b30cec09a89a683eb020c0fa8054885b0ae448880b106460bd423684a5001a22b441c8023066a10b443d87570eb60d4408d80b1064620e448a845911e608044a485310bea02c423683dd08320fe448988d703aa26da22cc0b10106116402a45218a72170a22cc1e7016110b6046819687d310e418e437987f2063a182c323057f020c0f380548353010401181190a2e06a215cc0b104130c8c4b640b18fc6003445680ef016106c61e783a682630c9422740b18fc6082400c800d0eb61d5c058883905721164388813111e6011429585db08ce148c0e98115122205cc012803d0362244c0fc80910ca20c142cf85f307d201d432281fb0432245421185790b06117c1bc82bf09ed0fa60588135107106c619082f705ea0fa42168521061d04c6012807d00de00dc09881330361052e0d9814a8c1302f405b826e87df02f405b859c80db009401a8037017a02dc0d9859d04de04cc03642b990f611643ab875b0e22244415c8321085e0fba15cc7e308b2082400c891303c20ae402542098412235a2e8c0130116063c12580988b6b11f420f45a78436087413743a9879e0ea22cec2110ba1117609c813b04dd08263888209122211643f1800d115a03dc0588839004a045400b897b0a4e14fc119834906a2117417b8313037a00e405781350b3a026a22ec7570eb60bc41cb838f08ba0c72104c71112220a4448984590fc6003445680f710f6082402482b98a4614b44a0837b12261f8c00688ad01ee02c441c8025007a02340ae811700de01f447980910572169a290c38f0639082605888390fc6076c479807d041111763ab875b08720e5a22cc0b1067620e21f3c42308b90c0607782ff8846171a128c28b01ad09360998776834716d42d140b18fc6005c00688ad0fc6))) (q (q (ReplayFast.packedGroup 6 0x198436486370a5e197c2d485f68cc3091c12289b28cbf0f3436546598c260a5231ec52f128217b2316c117048a09244df86a881ab0e2c06a46278eaa148a30fc40906e115561228249137e1bea158c555052a187c21d848d0906090c041871105621c5c381870b09e213942e24555889e1b4414a85550d55187e38e8613848e09140f488388c23079429c455588321c740e083790e061ddc294895b0a4614bc295846703c2091c122855507ba26dc3908605929207ec4d045558e221c5c20c871d05f20d2439280e3078e293a1bcc24704860de229cc1b514a5038e06c80fd01c61c5c14e86e6889f01f414a438589ca18f214bc10705390a5614b873f052a0f14382832d1306009436a83850b660cfa1c2c245049214e42aa85ed0c6e1bbc151c117137d0a5e1e782958e0a0a54358829712fe16ac14dc32d067d0a5639a826504ba0b9414a8705048a090c14d873f0792189c30f82930c590a6e14a826504ba0b9439a870501e20a8c1238269048a0924083829b0c4e18940a28613002a009409e429b852a099412e82e50e6a1c1407882a3020e09a4121829b0c3e18740a286110fd604f214dc29b0cf20a4c0f586148547091412186050c060a4c30342a1811a065a14ec38501a90a563828295052f0f343a742958e6a099412e82e5048a090c14a86930d320a7414d8661089e1a1a14ac24504860a5434882a30542197c2278682852b090c1498297052a19ec32c844f809a1fac044444d864a113c275844c800f001c4884a7381f229ca0bdc17d02f626da524c9e7149129ee1a4875a94f30efc1b183c2812b02541a3491d87f2107a1a6c0f1049e077c270891c8347068c1a64a77879227d24e7c321139d29d61bd80e1095d0e3e270838e935f137c4d7491d923a2932539c4e50749128e251825894e317244db4a6f879a0cfa536c609006929ae1ee82f68d1b006c0788a6a8ce319ec338817d0d1929ae12780988bd3093c0c3404b81f6093c2f4804a94d3279c4db4a67940200ea43ec0e310f9297e07e8a5e8f2b1e4c3ca826e94cb04343004663811a198a531c00b030d27f62a48046871f0b64155418b871e062a4f7c20713f917b608c85ed13dd29860b2851484ff092c13f495f824e257a52fc0fb1231267e4cf825a94bb05bc0e64a5b878e227a52cc4e3074926d61ee89b494af25243694a55896a12c420e4a538486091c0c54a51867604d40374a4f89be0e924d9c20b13410eb610589b2805700ac1d64a4d89c20b641574a4b848a091c0e64a4989c226ea523c4df13752916127864c9487004401a4a4192b60e8a0b1c0b902c526d60da89b4873b0c341ce4a3f83ca072a51ec423147703ec27088d6947303ec0254a37810e06d426e438d871a035a2f2c1010bc91dae0b281cc8b230d5c2c8458781ee12be26f8586895b12b4257845a85a707343b582d2946b0ffc20d4033804a01ec01940d3820a034a519c0fd09be235a0b6c16d00290f9e1c280d686fb0cbc1f3408f811e02341be4a318496278a517c439038d28b61228247134125b64b68996945726142234a2984aa120412d4a27896e12cc1de4a2589ca111a511c14b017200ea510c1f9038d02ae0d9814b015604ae2588372806704ac3bf80b90065287603d8025017600ca507c423066615e22d1c423066615ea2b0c1d909ca15821bec37d0b4528261af849293ff0f1c46349f382da0f6a4b9c04112e527a60ec89cd89ca26ee2118442937307ac4c549a783b213941fec0f907f9261e19e84b3096a08644ff497386f624424aac0930029054616d83cd02a125361218247031d248e01285ca92430cec4d442c9859209da185c1d9061523761bd88dc8b0b14fc2c2491d937a173c2234561884615820dcc2870371245e005809e91f70c9c08389b891bb03841cf46a1849a100c35048d9864e282245ac16f13991a86126806b0d411e0e020837b140624442d445d7835e1e0a22fc4230b56175c22f833f09ea283a1f7c3ef007101b603b806c875b100c35040d3870a034a1d5c2c505c90e0e1d683830755220e07a814e90830f2c16c814e8fd700944c147e381fa03ec45740d58492091406a438f894e25da1c6c38f0719096e0e5825b038d1da6189831b08a51d9e2a48044815712dc055826e8cc7038c06145f192e6280a2f2c1e313e506a619a81a8832f03840cb45c3866217c228dc0eb0a35032607180c884e300f44c341f383e609c22bfc1db11b115ae21b89ba899707943f1412b867a04aa1a3c387068d0b8607382e0898310bc26542fb86460bea218c4370bc909f613e89a6868710c41a14271864a09c2255c2db044d12760de803a84a304dc1284495878e0cfa158c32312c906c64f4846c809f0dfc0d8400f922e013c49e800f092a14942d582b110820cc420c833f078a23ec29185970a5e1da43b380231292255402f81fb1246045c19c8435132226ec2c6866309f20e2c18783bb05f20d7c1fa896a892b003c3f5871108aa247222cc6090071013e45a8711123a0ac44208331009e280a158c00f0fd601f447d832d0e22106448e892103b6179c45a8289940625cc508407d80fa00944a6404f801e27e43f5400f801e220c006804f010201dc45a884102321d6c1048349123a03841bd83c90b85013e007804f041201460878808809f1da43b3896f017600ec01a81c30476) (ReplayFast.packedGroup 6 0x10c3b187610bce20f4011893d11ee1154291852f128227642f981fb123e26442b5828705c221fc147830f05f202544e345c38b8627d22b8c0770ae1196604080bb0939112e2d5844b0b51191e0f784528c6310cc0d3462d8b860cfa312c5ab072617da039c33d00e51876233893a8c3726dc4b885ee8c1f0b6c0074603884623ca067c3ed061d01ce2be84350432004418e8073019e26822ebc16b133d170e1e3800e8b1f03f44ae82b48aff00640234417882e0ad2159c57f0565155600880368a13105c2fc450383a6076c47344db85860b340b044d78d36135c1d4c5090751135e281869c87531434352422b84560a042c0435586fe0d541d444ab822a274a225c54d0a5e17b2224c52f0be50f9e0128a50874304d41df43858792280c2d585bb0bea269a15cc1db142214ac294846712b6160c18685868563046431b429d809214ac294846712b6029e1d08444814b0294053806e81cf1f9407387ae84770c7c0ba418780e20b34037413d823a00e2081c18d04f6175c11d8954818b153406240c1927a0002029c187083203043a28103066200fc02d8001027a1e1c02986c508aa148c297891480a70914040832300a6035406c89150dfe1d84298808d06f615ec29e84210ada1ccc127801b056104f60c3841901821d14081805b000225bc3628915002e14c42928047039e0712081c1fb04020e12060c4190002090c15c813d01821bfc06a86c50206180c14e80fd0f0d040e121848d090604143b0878709e2188c271879681ab0c8c08180528183106406083050d89030620c82b90486091409e861b030e1844399802306620064060852301aa011a060c03f0a5e018402f81fb018215e42108a4a8573021c000413d88321d8409e824f03ca1cca09ec4190a7204f439941878fd61064370413d849e1d8206ac1d303ba1cd4309876080d310bc52540018fd60002031c247048a135a000c187027a091c122806303f60004353820113421b22000c069027a000436886e103b60f9c2d5852500920ae406c80d50d9d0f9e00086910da1000603181fb00d204f4123824504020e140ed89a114961c8421083150636112402382b900020f9c3804449866214ac29284670b56110c501833f09b61e2c1e28355074d0e16123824513421e4a031c13d044207140e7838500c61b444c98948853716ac2d485250a5e170a031c063053627e41c24063827a08840e281cf070a018c1e686e280c70cc422485c300c614ac292897d0b56089c0a2833e889314c429b852f0a4a25f42d48049044e051c19f4385830e1aac3538331070a018c29785a90cbe0cfa1c2c6a7023218b2071c025097501a618480e3030e04f41238245098210bc0e681fb00d21ad439585f90a5625f4255800e80d304f407182d5048e10bc12281cd0442099412e82e5030e0e140d8808900d2260a1c2c2690892112c17b4309839e09a612382451071038e385813d01c60b5c39240e3830e1aac09e870b03ae038c024852b12fa091c122842f13ca07320e5c647009a183a0e2c26704ca091c12281c5039610d410f41b1848a090c30e8625053e18c20c3c297027a061c1108265130600741918267048e09141c28421086a06c4012821f038a073c0f5826901220c242aa85ab0bea29ac2204555940608243c543098612155410086d286130244184820114d626dc23385b10cc109a6133826504ba09a439987950dc2080418441b1870a10d42108297027a1d843b289830442099c1328247048a009436c821f0bde071429881cf0bea06c21c2c297027a061c4c1801d048e09140e681fb070a009404886d900c214bc2d48a030e221d721c2c247048a07342b681fb130600941c285558e66295c227c75706150e164c18025003a0c2650580910ade25f429785b100c2198214bc247048a21ea0c3c70b030e1084184871d048e091414b4309827a0e1438181d10612260c00e8247048a108c39089a103f60864368865100c214c42fa844f088d0e1621082450ad9061e0c389a50e05061e0c384190e390a5e0f781ca830f194409e870b03a20884132825d05ca113c22185cd0aca10ec2468483048a090c14b871709e20a942aa880901b2093c1c2800b0036061a2aac243009a093c07f865c852f0a5c373808d01ca0e12227c4e10e490e16127801b03a211042e6853f056329ec04f4295861a0e8a09ec295089e0ac432c813d0aaa1a9c0e080830076020c370848d0eb61c441b586dd0b1e1b641e483848aab04f42aa85ab0d230cb4330ca030e221b722aac13d0dc214943bb86110da504f6198813d0aaa19840e78023128a000c00c81970a721c4439746618aaa04f406e86278232178631380488aab04f42aa802307ce1a4429287110b560cc433043e78662035406c80490a46149429785ab07ce017a2aac023027a0cc41238245039e155437f80d50a72036439981c5003207ec2f080448aab073c0f181e10a721caa1f3c11707ce280c2aa46918dfe1ddc3758539039e1bcc07a804887cf091412483e68be303dc2f880448cc3280c37d413d860a04f22f4c01b0bd118f60418050827b04f4316871106621afc3418636827b0cc4330813d0d8a1afc070837b0c7a16e425786ca827b099413480bf027a036c08c80bf0106043c2ff46878662280a341c52f0b52280a330c6610cf70c9c15f46618232)) (q (ReplayFast.packedGroup 6 0xcfc37183c704761b7220ec7390d6e1cb428486da877b134c4ab42c58fc2137c3ee42c3802e0ef2107c2c50586083a1e1c1b50785105628187f503aa1f421ecc41f0836100423e402d811200b403a43c388d6251a1dec0fd08aa150405043b5876a01b407c80ed10c10ed603688bf01be2232018c03108350e7e1888313077d039e1cf80e701fa21f2073c39f01cd03a6074800c873f03ec072857686d3078c272865280e7078c272829c80bb01743eb80731142179c416800d0e2223d419a85c280f70c44238405d8e6e1cd41b1805c80f325cc538405d91f2017403988a112de23d406a887106f6003400783c700f101ce039871111e901ce039800c80f320244b3875b08da03640e781ef06920f740368423073e2614220407380e61f5c03c882d079225ec29285ab00ba1cdc39a80a50bee23e2039c079105a0f2402e8967039e0c8c333846d00da0f74195807280f30cc41e48391027e017439b873501e6008c20c828510e201e405780b704a20da403d85ad14050da64d283f905f204541b5860a84a3052c206407b9196006c29f807b0026022c04d83490eb60bd414581f913f501e6011828510e2017439b8735006a00ec03c8027029601ee1c5825080bb00341b485a90a5e16ac2a6807b105a1c4447a87370e6a0cc402e87d701020c8c3ad846d11420d441ac85ed10e2252431b81fb022e069c1f2839787520a3c009838c80bb1c4447a805d06d301ec416800d06621c4431688f480f71c4447a807b114200341968a030e2223d403b87d700bb01742d5407380e623e2199c40f06e90a16198811900be14bc2d48686830f01dc02a40a5867a00943bf8035006e061c0528284862f29840e642cb849e006c135ca63013d0876127800483130e5c2a88493095206420c1c42f039100160c480050305029e2dd85f5014d06fe2148339094102d619980b50fc20b2c3a78753062e21e42f3883712060cb422a85230b2e0f4c1c581270046087417c82f706220c8445686b9077e0d741b28303037e0ffc0a584150b4211f210ec31710f20b2c093874f0ea60da410e83d904d61344187421d86d20bc418b88790596049c1c5821c86d30c5c43c82cb024e0e2c1e980bb05ea0dd41888413037e0efa18bc9030596179c41b80b50fc2005c01e832d08aa148c2978949004607ec18b40b58596179c41b80d510f225bc48483230102015409f8023016a0da218bc94106f6023417085790a2a0a1c210876a85970ccc48188ab05960c5a1b4c1eb11a90b2e165874f0ea60d8e15d832306720b7a199c71112110cae53485f6859722ac481890f04121d6c2368909069203cc16543178fc20b3e1968a7685970f741e483f907e2235448685f70b56287c0ef800e84eb0d5c027421d8832243438889090e9e1d4c17b81a7063a0bd419583390692240c23e821d0366104c165827509fa0ed4304837285970f141e988ab140616ac2dd8a73001d09d63a78753077a0d840a5828d09de136210ec74f0ea606fc10e827504c2244c1b58367077909ae18c831506360f0c1df836305e908763a78753043a046e18c8315023508763a78753043a0c5c18982de843b09ac0df821d121e0ccc388890908320b2c17b831d05ea0f9419d840508fa20dc20e802306d20d941de8137025e21e415088aa859708744878419121a0c8c3f084230e222424138800e837f08744878419121a1c44484874f0ea606fc16582d1059e13f40d38313062a0c8c48187e108aa148c4b98879039a12ee00980d6837f0874487833308321d3c3a985010912134426a847d04ea098448980bb115612ec1b6841d037e06740e644bb8e2224243ad890314ee1f8213ac60907ae12fc489421d8e2224243a7875306720aec16f8323043a240c3f084f909fe0cb420684550a46149429785970b5612ec30484591226004400e8025097e20dc044894907a607ec1ba827505e20c3c23183da89771d4c3a7890304c2244c05d8a031155103601d803705df00a4304421d92060c8c3f0871112120c54189821d05de01742cc421d8e22242419c874f0ea607ec1a98837004a087410d8a6d08b201ac0a5836107850d4e183894885df0cb43888909067211cc23a840d07fe29dc45585e701760f4c41b837300460d4a16fc63b034d0aee18a863084eb0ce4239847109f213fc1ff840308020c0c304830f06ba187c17c411f843a12ea05ac80912ce03640e7800f016a13940f7890c816b0c8c1bd87510e9a02d453d83a2816b093c046801b008217042dc85bd0ace16244a085150a7e0ab4157815d02ce02d415d827505be047c17744d7822e05721d4c28f05a506be0d7869b07521a7a0d7c4f509ad00ae0d7802a8427084c45a45eb866e17aa06ac08101a91a0e0b58a3e8cbf0ce44b6465d80021c3a2c6c0530ee905e600d817888730ce42c6406d80da003208dc3e9034d01b632e87e70ec61d843ad87110692246421c88b10792197c08d806d1079046e32e87e706461c443ad8349123210e445883c90cbe11b41f2835106b21d8c3b0811b123e198447b81c1010600ec01b836b06ce00a4202859e8cc30cb434185ee8cbf246445880f310fe043c1bd8809073e01dc2dc883d0a5e0ac221cc3230ec61d840d3808101760ec401d8a43004e052c1468439039a0f4c26d465d8cba22c4196871114ee246232ec7111232) (ReplayFast.packedGroup 6 0x139421189110b9229ac21f4191865a139c1918199008213c41bd84f709fa17bc10085310a6e16ec2a685a312fa01b40c883b5044e1d6c1a483a305320b8227ec8150ac2206a27bc37b1166231407684ed83b213b2278c7151032230445788bf03b20bdc1ee82a6859b043c49f426d859a09b410f44ed89ca0e82273c71107cf01dc028c3e700a106ee21781ba89ab07840ef87be89a70004386836289931c7c1b144bd887213e418744bb878e232225bc707094112ce1e380b4894300041b143ad822e04d40ae819884830ce41d6423f847e090428a43d78a7e245a101c4a5040502861bd85d4813b093c48b85e880070284001809c832f008c19a8197000625121c9c759065d06864d48088833b06740d08014836300f40d889108487077c12142a78846001c2204147854e051a018c4b5006204aa13dc26104f60f5a159c1d90321088e1c9857a82fb01b415982230ced01c60be8070891b0b1c26044838f8613943df404b8036012a23bc1e308ed0ef625983bc88a3005c228402b843600aa033c0670d4102ae0e180aa811f0904047404b83ba012a23bc017147511a600b8a3287af29541eb432f865e29ba228c1e31479112607c884087c712a412c43c3810625921a5c34b09d211421d8c0bb07610e6e1e38a5882d3098412a816885cf0e6c07882e6868f16441a343c1801e075c05a41bf837e0eae19082f687431d6c236834907ba28ac1d14217842e10d4510439d851e12ec1d442e98bea16ec1e384df073a160a131c26305d10e6e3f182e701fe1f0a173c2e701de03cc3f242e78fc61efa140c38b06760e82118c28104620b9a172c28104620b921b7c14b12250cc600989a08637098c1d5430980321a0214bc4df078e0a5a16ec37506de12f450442a587962962151c21308b104ae25b812a82470f1c30e8122853f0cc44fe429793320a4e2a489ec84d303ec02e42678e22010c07341bf8c8a06fa124c1df049e006c4db84c9013d08362d2899a80b30c9c02c418b878615540c5803a810f11e40e08087041a0242121c1d500b906ee4cf8450832301b40e8889b02d6040c3e281cf07f226e417d819103760f8a062c0c50a6108ee147856c83fb0c8c0c3410383b6075c03681d703a6040c1f988948207073c0e981d704d210bc44a870d0d4605ac26082c7031a064413d8103145106661218859033207f4430829110ae074442d41fd83fa0664121885903aa269442b41fd8332090c42c87a903a6076c42b829110c1033e23680cf0eb507be0f781fc843b07ac0c341998332215c4d287a90e22217442f85bf065a012429285ab047506c61c986028333066420c8860833306643d486e90dce06c41b18862800f08042e485d308ce001c2d285130b6217ac113850b0bed06c642e81990f52090c42c86e508da0f744db85cd0aca216c0d8880113be069410e41b1936e08040d880068333217412188590bf20cb429285ab0e220cfc0cc885e84870c14388885f0f52132c42b841910c2078400c80470a4a16ac42e807d10020cc411dc33f03330f1c432417d833201ba0a3c1470736139c16e415987120ee2060c32f092902460488029004e288a048c035006e06cc05c4063805e018c03e893d0e22091412480010cba1b6c3b68017099a148c29789450c6e0a8c37b406982b21a72031c0c1060a1ada017c02f04761ca2017c0630e9200bc0e7826704ca091c122824900d214c404887eb0daa087c31b8117039a0c5418d80d70dde1ce417b83dd0e2201e439f409180a61ce2034c0690fd61b52034c5f50a4a018c3a4802f039e007c1338265048a090c02d821f00d21d142bf86b10e6a02444dd8621053e18a2048c0810611018e3f586d500c61ac400c802f039e091c12280470a4614bc30240638e6a0a5c3a28173091a120c1218739000225bc040873f09e219e42728622805f09a42468483048a090c3a28739000200bc3588967078204240ac873509e2077c152402f8e8a007c12181e10032011c295846700c600bc0be867c805f1d140f0801f0c2e19cc017898280c726dc0318748803f0244149801f039e018c23e430980021ce2149c309003d0246309858d0122007c0e78247048a030439681e10d6e27ec15f4091803e073c29c401f8526007c04886b703ce007c14980910d6e020c123824513f60152048c293003e0244308872c8123007c309858d001a00640488423131213843c0442983f6073215bc393141d0a4e000893d003d024600f81c101221dec000801f010e1374000401f81220a4c2144007865e108c2e485a5095a174c289852f040217ac2f98227141a0adc003801f098e13da214c4290fd61b6a214c09104ce099402d821f00d211f220ec02308910a4e029843b08f909760118335040202ca031c06303890246048823b837a0de20d8c4e105ae11a4223409188ee11e411d87eb0b1a024405a86d50e720cc4000896f0e7e137c1e3833f0b5616a42fa852f0886252421081fb149502462c6848d090609741238245134207ec2c084ed012206c43c086db001a252416b8a1283630914121800112de0204214841d001e1e3c0d884e50c460a4c315441d883a1a2c3ae44298dc61b6420ec2d7036108ee23c8247048a10d44d0806303f6107411d86cb0d4e0cb44a4852f0b520cfc38883c70d7d08ee4bc832d0a46149429785ab1292)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c02087110132005c0b382c3008e148c297852b0b120cb408a82e703262524183813709de003c23080a30c950c1e23c88af118613844e54193903204dc40f416783c2078c44a40a3849e064a04cc031083201f414b82211036226c00c8307008e14ac29185270a52159c297853f12b618dc03684190e2222fc07e8019049e0e6c1ee804b000a002c0b380990146151a1cdc4190e2222fc17c83490736231a183c1dd00d90b8604681170a350a5e018809708f2070414b82c987f20be420f849b056712fc1b6825502790a5e0208711012e10643e2803108f21eec3df8483022a0b9c12786690946196a04bc03109960a5c3888097006201f415982c900321ddc0f0852b08ce0b840db84bb053d0b8638888c11376118445742c9812e1c44161c32d1132296c4fa42b3903a20440db8818852f1c4404b8419065a22fc50388c6826f0f1c3b34097808200c404b84cb0f75025e02084190f8a1f1c38887c308be106426a87c4806300c409b8813012e106445380410112085c449801903c21c44159829e837f12d4258841a82f7045c0fd8438826f1c440df809700620104044817b002e0b844f6852b08ce040c1ee84410842148c2cb89410a5e0cb414983c500020ce416182970e4e207c09b894903f60b7c4eb831309fe1ae412842c386721c6c40c82c30c6e0bd408b831305910b8600b808905ee0c54189831105f227b42918597128214bc1968293078a00044ca82c3026e0b2635c85a104a104de08b80a902ba094409b81988587206401189490c6e07ec08b856b097906fe388809702060cb400b804708320b0c45f403180620094000817b067a1c1c18380310e2206fc04b832d11261ddc29285ab05660cfa018c17b004a00041708233128e06f41fc802b0bf602dc05e836b06da00c422c85a70592047a170c09702f606fc38882e10bf2148c4a083b5004a0eb42e543b58e22000438d8395804a172c1bec13b027203b2170c899002e0a5c44f41bf82f600041708707037e229a170c09702f6009419e832d0002106438f82e111360c1e11981bd068600ac2fd830f08b20d9c1b584fb02b10b8620c8711117e17e4161c5250b5627fc19f417b812e0b0c0bd83b5115105ee04b817b05860b8438883070876010404484a1093a06f41fc823306da16d2183c5f9036e148c20e881885c30b0c04b817b00820224170821711390b86388837c85870e5404b817b05861c44170841910360c1c2f742c3883223120bdc2c302f622a404b83b58e22229415bc42304e201720dbc423007a00640f087771312148c2928625141d05ee020809705861c44012817b07f206f411985fb05ee0dac1b6836706220c4c20d83ff056e108c081832d12f214ac2ed81b707710ade46084550a4625041d683ba82f71c440818025007a0cb400083b5094200642fc82b70a56148c38d8467141e26dc1ee82f705f20c4418a834900e217e4295810308ce26dc1ef83e1084600644c484c50a46250438d8719004a016c000808f02f607ec0d08117027604e44c7866302960a1c52e845882f717e42958467136e0f84293853f0bb625f4211801913120a4c4b18a0d044e266c0bd850f028e027a250c7110206226421f889e856f108c01e832d05260adc4f643b58e2222741bec8c100320a5c46442b793120adc29142c3812e0df40128711052222fc1fc81bd0bf608cc057834914620b0a1bec37d072b1064453437d8e221064462889b117e17e429285ab0182231a04bc041072a0df41da87990112025c10bc3f9037a251c24e82f913ee047204bc71108761ab400080970022009c10b8250812f1ef43dd87c3086a008c01f843b0d5a0cb40008037006a06940d981c3016e29b44ea821702ca025c29885990b5618dc19f8117078a13fc21c4097803607542b185170302025c17487c8876b01041be86ad04320ed40d981c306ad0ed601285cb0d5a000409d82a286fb01043de83950f8e12841da8799011217bc10085370bb60fe40de849d06fa0be41ff836d08350ed602083950f8e1ef438883b50f7d128602083950f7a12843dd4195834a06cc0e18225049a0652250c1d50f8e1c443e1845f8f9210fe52389e701810ed619687c313d217242fa897303320cec1c58135072f117c0fd8920872b010420c87c486af000422e80e2831706d40c541ad835a299a165c45d12410ace25988a485330704165419383260aba020c0410cf60a62020c2b30bfa0102177c1650bd10b8620c88be859b13bc2e242cb929e00dc01d89ef05dd0ace04182998e22010212bc25904ae28041ab837481db052c151404189ce0104409803f0832229c07684b7115106462e085bd0ace14fc16540ed8646229402e84e50846269417b875b11260f741a48243065610fc2e485cd141e15941ca80ec8083010420c819104930c8c4ba419183220c8c27384f104920acc1918001134a0bdc3ad83dd07ea0f941a482990a6218dc4a485ef022e07ec39181a706a20e5a14cc5f5144a158c29e889b01fe0b2a124c32311661c2403689a505ee22541ee81d5054d064619184e71032205440e881b13d207642e68565134a0bdc3ad881107ba0d2407f80ed8bd2002c124404180020104076870706c503b616681910332134c076837b000213b426441918e361282020c19900820b3419181911152229402e88a706f6) (ReplayFast.packedGroup 6 0x16c42d4897d0a5e08a405181a505161032054c05b0f6616fc0868119035217fc0b280a90355031e20c8035015a1f443fb80310fca077c3fc8a49065d001e3e884230d7a1b04011803f082a17cc1008007054e09744dd853112c20f7c1f0817f02ee130c2d1808f0a2d02b604e8419006a031c05687dd0d8e000409cc20b0ad60aec23c824109f2038618782f9067211c44eb8403081213fc304837107660dd2063c0310ff602b43ee81c10fea01b407c87d301c21ed406b838b00da16ac2d4853d0a5e18dc08b81150036093c068808b018e02c2070c32d0896035e06087fc815b00c43fa87d301e608840be81f90159028e31b8949022e07ec19880d6813b106401a8153013a028c3cd832d00620d143cf40a7804a172c08b8987027204ec0a58039015e16fc0a640a3813a054c20c80350002028c070807d0d66009409a80a71241038603e8031065a00043d687830fbe01f43598394814703840514093867a0094000838b026a038c4cb811f0436024a070c001004a0cec1c581351242265c053c2150422024a051c031013a0f240a9832d067e16ac2a68025083200d405185bf014e135c2e540a787920cb419f85b30abe00942e58117029e0b6c3dc40a387920cb419f85ab0bea16ec05180e106f61e0c25787fe81471edc3d5842303aa160c3dc409d82a6106401a832d0f4601f43ed8415014e1b0c000833d00fa1f6c012803101460cfc2d885b312fa157c04e8195007202bc05b80bd0b4e038c08b81510ff1027605185bf00fa1f6c01286c300020cfc2d885b312fa157c0208039015e02dc05e814d0b4e0272053c0310fee1f4403e87db082a1b0c19680a704a60f1409a8191050224842b784f503f60832129c001004a01f42fb832b0b620f744be82f705f20c440ca803906d609f40fc8670832b00940ca4191804a01f40c840a78fa201f43ed84150f66028c03e87db004a1b0c2fb832b0b5616c41ee853d12fa0be41a480410036029c4e04153883200d401887a502a60a5c3fd40ad80da045416a824f0c9e193413c825281271164304814b06c2024c0564297800200942e586c706f9054e3fa807d0fba00940a941918002010409a83ef1241054e1e485f70b66157c2d8897d02fa01b407c82d513e2054c0d280a7815e00e204ec117124100d60188297013a00d40c883230792000417b875b07ba0fd41a482b106ce0afc121805d0656139407c8a73014e17042988567129207ec4ba805d0eb60c8c3a581a706a20bbc1d4436786920f741e4832d06cd0ac63ad832305ee0fd41f283dd0562000431e839b0de20f24121832b08be21da1cdc2b106460cb433083850dea117c440419185620c8c1e4875b069206441cd82bf073a29cc4ad89750b5e17dc469439d860a01721cdc323065a19841c2897511b5064619182f707ea0f943ad80010dda18f4433866108be21ba01ac09d052e00d41918031065a0bdc3ad83dd07361d6c1a4832307920afc02e824301f20644539439b86920f741e48367867e07542d580f3143d00d6191803107920cb401a8367057e20821b3c38510450d160ef822589ca0f2450185ab0b7617d41fe4185886a00042ab81c7051605bc3048a42813b0a5c0188225068a027401882b1073a1d6c1a48001030a03cc1c583670a6214bc29e85a9018202d404181c100760e6c036436786460bdc1fa875b0c6e252408b81fb057e0c8c3a38366830b0ac41ce83230792000407983bd0716061408b86370a6a15740a680af07d2020c49c43e98e8e0d8a0c2c001030a0ce42198997034d0ef619182bf12150e7631e887485630f2453d82b086cf069c1a8839c85630ac429088dc868b08940188297068a0c1446843458646008c196866111da0a844ba886c844b0a5c18e832300620f2401a8225057e20ca112c09d006100d63ad832305ee01dc01289df006a102c112409d8eb60d2419182f707ba0cb450185ab0a7a158c04e806c863b0c8c41482f705fa1d6a14bc03106ce0004224832305ee1d6c1ee83e507ea113c15f82970e86117c1218907012e0caa14bc44f06460bdc1fa83e507ba1d6c00081d50c36120c18e843506720fa414b431d86460cb4203843507ea0f9419c897507d20c741a283bd138e11d43c886fd03f60b6c08c8a1489070c8c17b83dd12360d3449a446180de0cfa227c32305ee0fd41f2875b089e0c14467444f8e620c8c000844f08bf0ce44d683e912b1113e47485ef0a5e16a419788ea889300044738449060a2412224c78908920d8c498409d8036074404e44498bde080429b897d141601b21b3c44906ce0c8c17b875b057e113c17e8830889f0c8c01882f707ba1d6c0ea82fd089e213419583cd109d002e00585e8889f000436f836285fb01dc01282fc86cf209c03b802506460bdc3ad82fd93be00d4205841106ce18fc31a82fd0c71112600087890c66212a220c4ef0d1d10860ef89cc813b03c404e441d8bde080422743b586c623a21d6c11513390e6e057824f00050a9607c82a4860f0b5430742c38432071a159c9d108910a5e19c846f12ae0c72112c36b06ce167a0d0c0c10169064e03b80a482cf0f3447540a3879a1fe204bc3cd016901be1e6893480830cec0128001034a070c0d9822508ba07ec0d0806e806300c404b8507008102661fc82f90936070415940418062025c0e0841900fa)) (q (ReplayFast.packedGroup 6 0x56446788310eee14a42ae8097012600bc0534159865a032c096c2cf0061032e2f3883102fa2082020c005065a076c09680190eee0a4c295897d019600c414483cd109e261c000c0250002010401c80bd016e169c1098356819704b419681db0bce032c36e80ad0dc5032e196801905261ddc1e285230b2e02ae19c80bb02560aec2b582df00ae0c4c27c8159077e0d741b0812f01560dbc15184bf003a032c1ba4167878a02ec09582bb0bce25040ed832d015a0ce42b582df00ae0c4c27c83bf022e049c0ae880e825b076c196812d00620a2400b8167052504b60ed832d0bce209c056882a80f31c440168035000a01e43ce812d08321f72096c005087604b203cc035000a01e4094c4190bce1e9203cc035000a0cb409481d500f104b609684350b9600440fc82c2825300d4002807b8bce1e6a03cc5e70f4602b43d3402d8e2204a403c8419005a241446781e100321ddc291832d005e02d414f83c5079a01ec05d8030805b001420c841500460cb40c685f90032148c297806103f628b40168789057615ac499812300620f3414f402d831a17e4291852f065a008c03081fb145a18dc08b8019000a0a4c1e28339144e0aec03d80b3016e02ec01684ff04a101ee2978637022e289c19c802300c207ec15d80b300f613fc27c835100be0c3c4e386b902d1063619687310e5e0aec2b5812300620616077801702ce1d9a03dc2f9066601ea0bfc32d02f90386239847109f21004070417d8eee14942d58495016904a603c812903f60d4a094c32d025205ee53b803082530f4c094416988020f6c0a58011007104a619680bb025610d45258128826f0dec064808d050e0c5a03dc2f905ea0dd4204807a80f3001401a80790fb60ce400284190d6600bc19680bb05760f4c16280b5078e0cfc2d885a90b6e14bc059863709ea13fc27c81170a22017c02b84b90d720f940a583d880f300d4002832d00f21afc3618435025315ac091c339004602ec1e982df00ae0c4c27c839f0772045c094812f01560d741b78637097e14cc1ba859b01970bc4042ca35060501e6042803500a6008c002832d01960f1c19f85a90a5e165c030863703f6045c20c86c700f1032e20c87fc810b021401a40b3804614bc2cb806102f618da042c435000a0cb40428981015b0f1c19f85ab0246031c1744085800a021436586cd078a15ac05d833905be015c27c839f022e049c31b8a050f7102160118005065a0cfc2d4852f0b2e018431b81fb022e1b2c3668079886a15ac05d83d3087213e402b405f86260e1c4e382f680af0c3c16e4027826e02d2002c005064e009c1e1804300ae001402181090069015e01a802700ae0012013c005008625bc01a8027064e23ec10e802982d607ac0de818d13560fdc12a816904be087c51785751391009e0568004801f05ac4a584c101960a2c00a8029043d00160be8043027205fc0218139010a010c09c800508da02044b381cf0eb6129412c83dd06460cb42f3800f01760ec426e805f148600740cd8027034a070c127805d10761d7c3ae86890166069c08d828d0851017e040819109b9003e3978731104e233c30d83b4800b010c09c893d001e017c02181390102259c0e783231286036406a875b069211b41ee83f100da0c742f3801b049e0014406400f80be010c09c800f00c602044b381cf01aa11b41ee83230bce1b5c40280bb09ba0ec404881a7023601e452181c3004e0a340c28834801f010c09c808112ce073c23683dd065a048c3ad84a504b2035417e800f1006201c26e8195849e06462088620800b023426e809f034a150c2b3800480bf010c09c805f02ff014c23683e501021d6c05d84dd0762290c0e18413004e0f4c1b9812b04060dbc08d828d09b6073202fc75b08da1294021813904b2017c191894300ba139404089670876073c06c80d502fe0dec1d0417f80ba0b34433405f808604e40408967039e11b41ee832d0246186c011805f001f0dec0bf800e80bf02044b381cf08da0f74091800f08da0f940408967039e0f7409183231286036406a875b0692129427284470b92173c297895b00be01841d2811703f60f140c88245048e26843804191944e117c448418593aa07320bfc0ff09d905f60218659027105de12c8359094e0bea0a9c1d503a201b20a7c3f9029d04e601a8153134a0fe417c81bd0996022409c803a82eb10643fd4153806a05461fc8025029f06f40a6c2f9007204e64fb89e2821b0cec1cb40358e2200d2056c327086a05d2054c97d1415028e18380b505b2017204ec4eb04e900d60548001006a0ce421a847908de04e201ac031083200d404e80ad014602a40868023065a053401883c907160ce402d8089065a0cfc2d4852f0c6e252408b81fb132e07e40c2414d80620a141e487ad03aa0cfc2df85ab0b7617d43dc8583061a12ba086c0010d5e043409c87ca821b0cb41c287cc815302b40518419006a02a401883c9065a05342fb85ab0b7617d421082e7021a003a0a6c031068a1fa2086c9af085a031e1ee84988153027401880ad0046028c14283c9083200d419680010faa1abc3d585f70b520e2c29786371292045c0fd811b0f9a045411280d1039e268a051c419006a027406386c3000204e400086c300620aec3e8805b01121f6c20a801b06720b7c18980a90ff20cb416d83cd067e) (ReplayFast.packedGroup 6 0xde40ed80490a4a16ac19f852912b614ac2338523036201e40b3883e80cf0cb4019802b00020fe417c8349037a1c440ed80490a4a16ac19f85270a7e14ac4be8031079229bc00b806700e2025e012811d04fe202a038c3f905f20d2438881491382223a033c03107920fe417b8311037a0be41bc8711109e06f40df802500e217ec0a480b7017a0db42e88067083605b40ce840480cf169c03380e2805b14942d5802c811f0fe44c5402b8002132c01540538bc60122015c00100560fe417c81bd011e115c4f184a904aa11fc23e827a8057023c02980c1006600ac000832d146e05ea029c0ab0057023c01580c10056023c019832d08aa14942d580a680571c44015808f14be00ca015c02b011e025c3a3805b00a60004002832d06860aec09180c58112085a04bc02b011e00cc03681d70092148c29285ab0b2e008c000832d07f206f40a782f9023a12a423f897708360ffc181833f06ba0f141b9402b811e00ac04b88328057023c0158851012f009404b40c18e2224c204bc14f000100ae388808f006601b40eb8001000a0cb452f80490a4a16ac0de83f9037e014c04b8217011200ac0128039016e02f42d38356815b075c3004033806604fc09c40ab8a0e0002049c47f027900ce388803300020fe40498031065a02b40fd89490a6614bc2cd85a9067e0f140de894d015502b600083f905ee0c54188823306b20d44049834300620cb413b8a4b12d611d425a81228067024c0188001000a0cb401980c5037a02ec01c80c1037a0fe423587a7039e02b2062c5e7006103060188005025100ce36186bf00661e8a049c031127a023c00081bd07f2278c23f847d1239023e1488000810f10ac4f9407f85f210c4187407b85a2047a023c0c50c6d00d604680e5013d00060008047127a00d2023c047010e1c44167832d0309011e023806f83ba078420c806c808f00040378711010e011c1968288808f01fc00c80470a4614bc31b8117129207ec110806300f611e432f809280f7006402385230a5e18dc29285ab00460cb42308019008e14942d585270a7e00f4291823f0a56176c233832d065e24cc2fb8423028212b403d406f800201f420c80010e22023c037409386720aec070408f811e006419685f0811f212c3bb832d0a4a16ac537884e810f0004037c93d0061000e12780fb0005001e23c822100c6070452a808680030004003806f000a1f7c20c87dd0e221f6c3e580b5048610fa037c007000201bc38888d30832242c0bf890680df1c44003806f119e106415b88d080df1c4400380930062006420c806f01822412037c019007a00bc19681e10eee108c0db89890a56148c29385250af21d0439e8743098a119c29f8377136e0f7c1f0806f01de023c03d809b003a008c05780391062070c0d9845d0219024e38880070832032c04989048197179c01e81e10eee06dc29585230a4e20c43a0873d08ce14fc011826900f5030607b83930169024e22a85250b56068203dc911136e26ec26283df07c201bc047817880df0d040d14007800e01ec000806f0e2217e429285ab03a60cb4291852f0bde106404980c11096179c018832f126503060608289006210642f388528127074c19685f90a56119c4db83dd05f20d241f083df1376148c01e8911098a176c21184ad036e106429285ab0bee14bc2f785270a7e25f4049803103a6006401e80ef011e05e404d801d0291024e0e985e7109e11f42878505045226c422d406f800e01ec00087110bf214942d5832d0832032c049803103a600641968293051201ba049c4190bf214942d5832d0126032e49880a7892a24da049c4190bf2148c297852b0ace074c002832d01261e343c585e7109a008c03081fb023602ec00c81f91236071c1278165002206040d28038812700641968293078a17e429285ab0a46074c24a85e710aa14bc002832d004601840fd80bb0bce10640fc80fd025600f40e2811b026e07240e3817100ae0a3c267811306d2220203dc007000201ec0498711065a029c018841914ee239a053c5e7083220a447385ef0a5e16a406088ee8127076c04980a700620bcc1ee8300814f0bcc3b983dd04ce0bfa049c32d0126029c018802503b60a2401e80ef002e25e417f87670a56148c293852507ba25f4488853f05f205241bb8349021a270409a886a814f179c049c09303b6209c21f882a8127108c0ed803d065a008c2f782010c3614c429b8961053614942fa85a312fa0cfc02489bb098e089c5068505092e051a03dc07b083223b203dc32d03b61c4447480ad11e101e6272829504e1001e388800680830e041d34007800e179c01a400780820004002800700f210643fa4079806a00040028129083205d42f7852f0b52035a003c005087601e43fb80070f4501e619681d5015a00143d3832d03aa02b401f802300f2108c2f985310a5e17d42d48443044617da03cc0050ffd010600280410e221f42020c00500021f5401a807b000a17bc29885f508321f4c4f487cc805b29bc05a40018e2201e401680410002024c20c88330bce04b2049c419120900060168079008200141968419012617e40e9852b0a4a25f42d58097014e212c3c48000814f0cb402080930bf214942d580970062074c14440978832179c425849510a5024e20c88e71052179c0bd4041800a0cb402080cb0062))) (q (q (ReplayFast.packedGroup 6 0x13044a5816b12a20b1c02e404d83d20132049c48b012502660b7859280af0ca402b406d83d20262018c13f0232037c036831b0061000600080c08043000401040e9800203a20bec001125505ee00086f882f300043bc417580021dc2006c001001905b600086b682d300043f8416780021fba0b0c0011175057e000877a82b700043e0415980021ec20abc0010fe50556000877c829f0004389414b800223820a3c0011259050600088b8827b00044804139800223f209bc0010e7504c600087ec825f0004492412d80021db2095c001125104a60008926824f00044514125800222f2091c001116d04860008886823f0004444411d800221a208dc0010ded044e0008884821f0004445410d800221ca07dc0011199038e00088e481a7000444b40d18002237a065c0010f9d02ee00088e28173000435d40b38002211a055c001102d029e000882481230004421408f80021e82042c001108901fe000884880f30004417403d850e07ec01e407180020014451406d839619aa019c4e3006500a60f588d9005101a6041832712c9017e3b483a680bb032c28f4057885e191a026c43d045e06ea022c0450516257c00983d1024e289c082837f024a10f410280b904de0b8c0af4045824e034a01ec1e9030500ce17584ef04e500c633a8655009a1862017c9e90402174c289830a801f07dc007810e803f00043ec40058bce1c44017803d003e106405a800100ba01b447e88ff0fb211dc002804501a2038a00fc02f083211f401880010e22106401784ef007a02ec00f800d0d761fb43f787f300f2076427282d700ae06f42fd83f904660d0c0088033031e106c1ac830f0ad21194332808f0225015e00681f90f9e1dbc12781ad0cfd00f6040854508d900c6000841900d2010c0178711017600c40de85fb07f208cc00882f7031e06fc189831500f200cc1258049083614ac2c4847d008601e41ac800d00d2007c1a1846308ca13bc18784d9011e0a1c15482d7007a24a2018c419005e11f4021841903f200340348711005e13bc03c80310ca6015c49284e1125100c600f80bb07a604ac02f803101220ce4388811302aa22b41df835f08c613e403f4057810a194c27180568097005c025406d89c2138c4824033881e00ca034c1d703b601b202bc419125900be20c802e809f0d24027402f805e035c0008711005e1de4055892500d201b427784e305ae015c34e4069805e24943f780fd005e2494055806d09de138c16b8068805f00bc0de82c8805f02ac017808112de13bc09084dd08da104c053815b00e1029e236808109ba104c05d812b06e6015c0d783b702c1015e09081570102259c3ad84dd06b20d44521822b0462099416082d2805f000438880a70bce20bc0118335017602ac47e87d9119a078439d802f0eee14ac29184670a5e291c030890103f60aec1e98339016611c427c840100ad029e00080a701561c4400684e101f50346295830d08ce03442c740fb83f21102071c0fd09be0ad42348529061a2902034c64300d219a206ac48d142d03461a48399131a0be2055c001016a02ac0408425015625bc2f3892d0f0a1e044248929007e0354191888b001a0dec19a8561125e0ce402f89ac8157106406880ab125a24bc3f9842304e2003203fc9c700fd02ae05580d18e2224a201ec0b5125a1fcc424888b03b600f400b82b50046148c29782bd026d02ae21a839106720f4c2f380d1022622b43f9884907820d7419a82b50046148c29785970155034619c85e701a2038c0fd87f310920f0420b40d187a602ec1c5812701a200c42ef89c50161038e21a89db1321038600c8a1a81af000447f409f813e161415640cb84c2087a060c24f11bd012e07d804a8157252428e8302814f07540ed87ce8017002c34640a3885e07a41a58130813b0e34009808e80bf0e2402f4099864a06ea049c4910125023e245808e812f0c9404e408787d6021a049c487068d023e24283a8810b04041b440798a960032038c6430c821434317406783ba074c02e404b849e0c2402583d70a4d014e1928259095213ac1d74045802e28e2019c47f023900c609785a0805b052c22c402b84960aba010c00d014608f4451401d8652061a002c1e303b60172000c001003a06d40198005065a008438883f9011e28dc1738115039e00c402485230a5e18dc00b802b0132107a015c237046a1d9c0a286068043000400e81b500660014388808f039e28dc01882e700420074388807d00660cb45378a77109d009e18f8974803b00cc00e8269003a036401580330002076c38883f905ee0c4c07e826701f603bc4bc80310a46287429781bd017602c406881170c6e20ea00ec32d00020fe417c81bd003a008c0198017008a148c2cb80790a4a16ac0168a1900cd00760008711003a00cc196802d143a20c400b8026805b00c400e832d006600040de83f9005a014a00ec02b000200cc19681db0092148c292852f0b2e16ac19f83c5003a008c31b8117037a0fe417b82f906220c4c03c83ba80cf06f405d809306e50076019802b03b60124293853f00021c440de83f905f20d240338017017601c400e80970bf5007619680330056076c02485230a4a16ac00083f905ee0c4417c81bd067e0f142cb80bb0bf60074456807986ba0d940424071800206f41fc8a1d065a00cc01582f90692) (ReplayFast.packedGroup 6 0x54c018800904da0f1412b866c801f00cc007802f025e000c0b3800700b601a4014400f800e00bc001805b001e04c40b680b9064a10bc0f680410086011c1f9845280870f544a584c1058e05ac0f6848f010e0fac021844d01aa067c082822f045a058a020c02f0006003c09880071296016c020808703e60352020c00f000600bc09880b902da011c1e78040808f07b421784eb09d2175c24985910129010626081ed064a0e0c020828f0215003e023800700b625a4040800e808f001c02d806900b901062c880410b220fec02f4043891210dc12d4033805e1c44068402f808600bc04180b4805f0184044800d008e0cdc01980d7024e108c0178187021900be00680890066011c0178126806700cc2e4852f0bde011a019c04713d200ca023c007008e018c08f4047800e0dec044804702c1018e062800701120584021800d01f200cc21d839100c6063409e4063800e010c0aa815f036a26e44d584a7064603044f08062818b001c04481610086003401984e508760e4405d81df049e11b43ad817707ba0d2406281e709de19fa062c0bb001a093c00d81df01f2139409e80c505aa0c34157858b074502d62fe804280c70fb405a402f8066003401780430846018c182846d0eb6030409b83dd06920d644f080cf01f6006c0624033808626940308179011205042c680430722052c064800d01f2036c01980d681b7079c041829881930184003817d004602240a083370239027e15280e2813b08044a940618cce010a007c1f5001d010e04e8003004602240ad80f3000e05a419b80b902da0e44150815907160324021841902ce036c04f80610a6216ec0c1409f8006056c079839103f6080400f89dd001a12ac06584e5050e006c12781df013d032600180c90832059a064c003022e18dc29885bb0112056c0c2809d8006001c0b4834905f2273c1ee8167013a045c0648636813b000c1a4800702d2273c0b382f907ba0274064c5310bea26bc0ab409d800602240ad800702d20cdc4e781670846061c0ac80c105f2008c05c816d00c207ec04e89c6818f001c00181690bde007a062c00d0336139407f824f088a173429f856504d502d60f2816b0d060a3c0c44073869e0252037c1d70019010e04583ac800710640448073028225ec291852f000605cc00580b501ad000e039814b00de000a005c0070bde05f2001c07301120504062897b0a56052c291852f0a4e14fc2c48567032e048407e83910086003412780030c6e045c0a1835b0955000e00580c7000501ce06280c9000e02240b08017001a01cc07040db86320c540d382f509a229e2064c0c5002e179400640c5828a1c4400381290256114400640c186a2025205ac4cb029502c623d806c813b1204244828f0139022649e8004805704e40918131025e13cc293853f0252108c07781db0b8e0f7400b811309322702013c9bd005626aa003c00701121c440588027083200fc01180b50282048c093819903b603ac1bd80490a4614bc06d40b581121c4401380b1083202d40cb8121021a0ae408740b5825e04e408980dd03b6189a044c0b10086009c02d8089083202d40a0812703b6085c06440b58162010c013805b0112106406280b50182052c0e980c983f20682060c0c1019202c205ac0c5018202c407b80270832035c07d877703c214a44ad81b701690326039800c818b02c4021802700b60312060c7110162010c013805b01121064091812f042e03443bb852b0a4616242978637022e068a058c0c1020202c40648023066a051c1b182a10235051e150817a823b0a8409041018492032620c80b1004e059c00f800d05aa139407c84190722009c0c740c1829e19740d740b18bba04c40ba812d06c5009e058802703321774091837b035610640a0803f0046082c28380d30eee07840648522804f02c40d58027024610640a0812509be003408081e3009214ac294846712b6127a058c0b103561064060811d032e048208ec1ab016203040cb81470eee04720a3c19701ee14ac294846712b6043c26f8587085a0c341a482f907ba11140f0811c828b1c4409740dd81b20374089831f06a9030638880c0816300340d581b101ee010c20c8073028e138c058407381ee0e4402181e309ca28442f0852b0a52045c2c4895b09560a1c155814500e506de1e584df085a031c14e41a3801a106409781e30086068a0d8c1ab001a03d402184190e2204bc0f180490bc214ac08b8589034712ac0958287034506ae11080630356053c0d7c36302b506ae0d781ab03620e4431e41b1835606bc0ac81190832059c0ae89410b7229d40ab41ab860a10640b381af02ae137c07980b18722045400684ef0c1a06ac16c81170cca12ac4ce82c104720a0c05841af8442018c2ee813102ea0d8a067c23b019d06ae1598636834703d41c741a185d6008430a418d83b200840c6419b801a090c0ec80fa8323104423740db929207ec0644047811a036c08c8046831f045417584ef0cc900ce0a980d70282003416a812f0066051a0c6c00d09de0bac0bf8272830f00fc1bd811903fd06160798183885a055a0c0c083026105fe27084e50255001e0038004823b141c08e40c9802e023406481b90a29044608885bf0c0d0306060811281c3251408f407380e6031c53940df823a03840ac40c1802e251202ec42f03da)) (q (ReplayFast.packedGroup 6 0x1400180890002002c0ad801701fa235c2118161000f003c0088024800b259c001c711004e00740018667004a0034277801f000e0b5c27180890009000e0168711000200740e780890046000c015812305c20662016c71101120452015c00102b5004e09f80128017002c013401b8112006c0cc402980020502013c001004d002e081815a800b002c0024027801601c2001c9c3000500962be800280471654001402180ea000a00fc00b08f900760128002803704d4001401980ee000a00ac33b0005004e00582eb060e0442007c5730005002e03e80028013000c04481150b290016175869c800300343888001000a05440014005800a0d24001807d01f6034400480770196075c15a852912b6027a004c00300fa03ec16a80d101e604fc00481150196181c056800300fa083c17682e500750026001813f07cd00063888173027e000c002807d001204b409c800702ea074420c83e30002064c078811503f21932004c0f9000a000c03e8173027e002c03b8009022a0f8c20c81f91489002e09f800b000604fc028400b801605cc08a81ad0d09002e07a80f90261002603381d1003d0016119875b0016002400187eb00fa001420c82f505f20c4418a83dd002a034c07d814b019603dc0ed80490a56119c009800e802b000c03e87eb07ba106401280190172007c0b381d5003a05a400d89b700ea17242e989410a5a04ec08b80030172006c03e801f000a056c012802d02de29740798015019a057406f401d80061fac05c8025004500661ee841900061fac03e80250032007409b807101ae13340f0852b08ce0084011c21913ae01ec0764021800601f420c80d7136e04f200ec3dd000601f400285f903a614ac2338013003a05844db8140803b0f740018025003a26dc0aa801b00ea045c011802d02de297400a80cd0041008e08b800302660086050811e803b000c0128179003601d408b802102660072010c117000605e400d8025005a05bc52e8015019a007605081208037009410a82110059004e00180250432248c4c3801313ad002e004871100061fac012800702ea0cf4491843505f2002c009c2d101d9003e0a589b70175002e3f5802513ae01ac0528191006d0026001802505f202dc01c8413016e0d841b84003800601fc0018419010a003c005808f001a000c00480050156004c05386510699004e0018009000a02ac07884e100f2076416d89b907ba111c01385ce801f000c005808f083202140048005015606f4053865100fe0d34006400b80061064042800900f20014055871101220ae403f400980060c140478009010a0c841d5829107ba0bd4053834900960032004c003001e029c00589b50011002e0018305011e078c00640098006003c053800b00120c142e3808e8017000c211800a8013000c182808f01de0022007c00f00060c14047852b0eed003e2c4800d00060c14047800901de07841278a4d00fd002e28380b28013000c49e80aa800f04a40038139000601f404840078442002c2118007001e00240128005024615c4098816b002a022c07780130b8e13cc00b81fb07ba14ac293852905ee0be44be853f0aba0c441a4800d00ea026c16a81170292220a009c221000a048c07785c70ab60f740d2814c801f10ec1108457001e00240968175000a034409881230bf214ac29384670a7e26dc1ee80ef002606940d981c30ab607ec16540138262001409180ef05f20d2417b8311003205d40968025007202bc05b80bd06da026c2ce841b0056022c03a819d0499003e001809100ee0094068846d006e05dc0ca800c80171064097400980060242003c0030122001c0e7812f03b607f4098400780de073c00e81308007002c0178003044200140918009000e04a420e800c80070824001800b04420014003816902b60034005841d0011002e388800b005e000c098400b801600bc09c800d001200bc00780d103be10ec001818112722804000812b02fe13bc16c86970cfe08d434a400f83e200bc00181810315002e0178139127a048a004c00f000600240b38003000e05a4005801f0026031c29b897d02b608040104013800a002e01780030262002c0ad816d008a000c0148117005e04c4005815b001a093c011809700360c9405c816d007e05640468031002605940b885150126124c29d84e9009e00d2018c42f03d202641ea832500da071c026820713d500a6001802f0262002c0ad816d001a006c011804502b200a40b280b08053001c0018169066e00fc04680e50a3214cc2a78065007a030a005c00302ae002c0ac8119027e00bc098837f001a0b64074800d005e000c098817300b6042c029824f0cae098c324400b805e000c09880b902da01cc192847b01450026007800903ea00bc0058007025204e42f7800b005e04e400381290402109c091853712fa0086505800c801724fc005800d020e07d40038021023e04340e882d501390086006824f003605cc014800b020e04240fa811900620bac010866e8063001c02d826d03de05940d440298aa6128c02b400b801a04240fa800702c2049c0e8802101390026003817d001e00240f380d7001a08040028141001602a429b4009805e04bc00488d902410026017812f064e015402c802f025e04240a08119001e003412780d9017e001c0be817300b6020c06b820105aa) (q (ReplayFast.packedGroup 2 0xe0018089000a1c44001801d003200ac0138001002a048c005802108aa07ec2ec40058e22045c00080190246006c00585590055000e04480050cce009c001800b0e2200240094003800a199c00187110012039c53240058e22003c0978027000a04c40ed80030c2e001c00f400f801e0224014400f89be) (ReplayFast.packedGroup 0 0x8089024a000c01382d70019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18792 : (runProg 6 (evenMask 217) (s18792,get4 s18792 0) p18792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h47 h56 h68 h74 h85 h94 h98 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7053,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1158,(R u116 Z2621 116),(R Z4753 u8 8)⟩,⟨⟨(R u68 Z390 68),(R Z7351 u94 94),(R u68 Z390 68),(R u68 Z390 68)⟩,(R u91 Z1425 91),(R u121 Z2931 121),Z5443⟩,⟨⟨Z691,(R Z7665 u104 104),Z691,Z691⟩,(R u35 (R Z1788 u33 33) 35),(R Z3259 u128 128),Z6286⟩,⟨Z904,(R u101 Z2307 101),Z3595,(R (R Z6626 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7083,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1201,Z2700,(R (R Z4834 u8 8) u56 56)⟩,⟨⟨(R u10 Z485 10),(R Z7423 u94 94),(R u10 Z485 10),(R u10 Z485 10)⟩,Z1511,(R u121 Z2978 121),(R Z5869 u56 56)⟩,⟨⟨Z738,(R (R Z7731 u94 94) u128 128),Z738,Z738⟩,(R u101 (R u98 Z1937 98) 101),Z3341,Z6342⟩,⟨(R u91 Z982 91),(R Z2353 u38 38),Z3661,(R Z6893 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7127 u94 94) u128 128),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u57 (R u27 Z1270 27) 57),(R (R Z2776 u38 38) u56 56),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨Z634,Z7477,Z634,Z634⟩,(R u91 Z1580 91),Z3105,Z6079⟩,⟨Z781,(R u57 Z2070 57),Z3417,Z6471⟩,⟨(R u116 (R u68 Z1034 68) 116),(R u111 Z2433 111),Z3747,(R Z6938 u104 104)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z7304,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1380 91),Z2834,Z5141⟩,⟨⟨Z675,(R Z7543 u104 104),Z675,Z675⟩,Z1640,Z3173,Z6158⟩,⟨Z828,(R u111 (R u108 Z2203 108) 111),Z3488,(R Z6522 u94 94)⟩,⟨Z1114,Z2559,Z3837,(R Z6981 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z7060 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1177 85),(R u116 Z2675 116),(R (R Z4758 u8 8) u100 100)⟩,⟨⟨(R Z403 u104 104),(R Z7375 u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1469 u21 21),(R u121 Z2939 121),(R Z5460 u56 56)⟩,⟨⟨Z712,(R Z7677 u128 128),Z712,Z712⟩,(R u37 Z1880 37),Z3271,(R Z6305 u94 94)⟩,⟨Z909,(R u111 (R u101 Z2316 101) 111),Z3603,Z6664⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7092,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1227 u8 8) u56 56),(R u101 Z2729 101),(R (R Z4845 u8 8) u56 56)⟩,⟨⟨(R u91 Z555 91),Z7432,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1521,(R u121 Z2982 121),Z6038⟩,⟨⟨(R u111 Z757 111),(R (R Z7807 u104 104) u128 128),(R u111 Z757 111),(R u111 Z757 111)⟩,(R u101 Z1941 101),Z3376,Z6354⟩,⟨Z1000,Z2377,Z3689,Z6917⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7151 u104 104) u128 128),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u121 (R u91 Z1296 91) 121),Z2797,Z5060⟩,⟨⟨Z643,(R Z7488 u128 128),Z643,Z643⟩,(R u91 Z1591 91),(R u57 Z3118 57),Z6094⟩,⟨Z796,Z2117,Z3437,Z6486⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2450,Z3810,(R Z6945 u128 128)⟩⟩,⟨⟨⟨Z332,(R Z7312 u104 104),Z332,Z332⟩,(R u91 Z1385 91),Z2841,(R Z5188 u56 56)⟩,⟨⟨Z679,Z7555,Z679,Z679⟩,(R (R Z1655 u94 94) u128 128),Z3192,Z6236⟩,⟨(R u65 Z859 65),(R u108 Z2261 108),Z3510,(R (R Z6532 u94 94) u128 128)⟩,⟨(R u85 Z1125 85),(R u98 Z2573 98),Z3860,(R Z6990 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7068,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1186 85),(R u116 Z2686 116),(R Z4771 u8 8)⟩,⟨⟨(R u1 Z417 1),(R Z7397 u128 128),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1496 u94 94),(R u121 Z2944 121),Z5591⟩,⟨⟨(R Z721 u94 94),(R (R Z7706 u94 94) u104 104),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u101 Z1889 101),(R Z3285 u56 56),(R Z6319 u104 104)⟩,⟨(R Z934 u66 66),Z2329,Z3616,(R Z6672 u128 128)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z7112,(R u68 Z184 68),(R u68 Z184 68)⟩,Z1238,(R u101 Z2738 101),(R Z4857 u8 8)⟩,⟨⟨(R u10 Z577 10),(R Z7441 u94 94),(R u10 Z577 10),(R u10 Z577 10)⟩,Z1553,(R u121 (R u91 Z3029 91) 121),Z6054⟩,⟨⟨Z761,Z7840,Z761,Z761⟩,(R u37 Z1962 37),Z3384,Z6380⟩,⟨(R u116 Z1022 116),Z2381,Z3694,(R Z6924 u104 104)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7170,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u10 Z1327 10),Z2803,(R Z5092 u100 100)⟩,⟨⟨(R Z666 u69 69),Z7509,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1598 91),(R u121 Z3142 121),Z6110⟩,⟨(R Z802 u8 8),(R u108 (R u98 Z2145 98) 108),Z3446,(R Z6491 u128 128)⟩,⟨Z1106,(R u111 Z2465 111),Z3816,Z6953⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z7332 u94 94),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1394,Z2855,Z5320⟩,⟨⟨(R u10 Z683 10),(R Z7566 u128 128),(R u10 Z683 10),(R u10 Z683 10)⟩,(R u98 Z1755 98),(R Z3209 u94 94),Z6248⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R Z2273 u100 100) 108),Z3546,(R Z6608 u104 104)⟩,⟨Z1133,(R u116 (R u98 Z2579 98) 116),Z3879,(R Z7014 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7076,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1190 85),(R u116 (R Z2696 u100 100) 116),(R Z4815 u8 8)⟩,⟨⟨(R u10 Z480 10),Z7405,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1504,(R u57 Z2954 57),Z5656⟩,⟨⟨Z726,(R Z7720 u94 94),Z726,Z726⟩,(R u101 Z1896 101),Z3321,Z6327⟩,⟨(R u91 Z967 91),Z2341,Z3644,Z6886⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R Z7120 u94 94) u104 104),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,Z1244,(R u101 (R u85 Z2746 85) 101),(R (R Z4879 u8 8) u56 56)⟩,⟨⟨(R u68 Z608 68),(R Z7465 u104 104),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u27 Z1564 27),Z3052,(R Z6071 u104 104)⟩,⟨(R u111 Z768 111),(R u111 (R u101 Z1998 101) 111),Z3390,(R Z6462 u104 104)⟩,⟨(R u68 Z1029 68),(R u111 Z2429 111),Z3742,(R Z6931 u128 128)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7295,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1358 u74 74) u94 94),Z2824,Z5120⟩,⟨⟨Z671,(R Z7519 u94 94),Z671,Z671⟩,Z1622,Z3155,(R Z6126 u94 94)⟩,⟨Z817,(R u108 (R u98 Z2157 98) 108),Z3469,(R (R Z6503 u94 94) u104 104)⟩,⟨Z1110,(R u121 Z2519 121),Z3823,(R Z6974 u104 104)⟩⟩,⟨⟨⟨Z381,(R Z7342 u128 128),Z381,Z381⟩,(R u91 Z1421 91),(R u116 Z2892 116),Z5432⟩,⟨⟨Z687,(R Z7641 u94 94),Z687,Z687⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R u111 Z3251 111),(R Z6264 u104 104)⟩,⟨Z892,(R u37 Z2284 37),Z3575,(R Z6620 u104 104)⟩,⟨(R Z1147 u94 94),(R u116 (R u98 Z2583 98) 116),Z3886,(R Z7026 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7054,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1174 u21 21),(R u116 Z2627 116),(R Z4755 u8 8)⟩,⟨⟨(R u68 Z391 68),(R (R Z7352 u94 94) u128 128),(R u68 Z391 68),(R u68 Z391 68)⟩,(R u91 Z1426 91),(R u121 Z2934 121),Z5447⟩,⟨⟨Z699,(R (R Z7666 u104 104) u128 128),Z699,Z699⟩,(R u35 (R Z1791 u33 33) 35),Z3265,Z6294⟩,⟨Z905,(R u101 Z2310 101),Z3596,(R (R Z6627 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z7084 u94 94),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,Z1206,(R u37 Z2703 37),(R Z4836 u8 8)⟩,⟨⟨(R u27 Z518 27),(R Z7426 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1512,(R u121 Z2979 121),(R Z5870 u56 56)⟩,⟨⟨(R Z749 u47 47),(R (R Z7732 u94 94) u128 128),(R Z749 u47 47),(R Z749 u47 47)⟩,(R u101 (R u98 Z1938 98) 101),Z3372,Z6344⟩,⟨Z985,(R Z2354 u38 38),Z3663,Z6895⟩⟩,⟨⟨⟨Z247,(R Z7146 u104 104),Z247,Z247⟩,(R u121 (R u91 Z1284 91) 121),(R (R Z2777 u38 38) u56 56),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨Z639,(R Z7478 u128 128),Z639,Z639⟩,(R u91 Z1584 91),(R u57 Z3106 57),Z6080⟩,⟨Z783,(R u121 Z2093 121),Z3418,Z6472⟩,⟨(R u116 (R u68 Z1035 68) 116),(R u111 Z2434 111),Z3749,Z6940⟩⟩,⟨⟨⟨(R Z324 u8 8),Z7305,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1381 91),Z2837,(R Z5144 u56 56)⟩,⟨⟨(R u10 Z676 10),(R Z7544 u104 104),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1649,Z3174,(R Z6166 u128 128)⟩,⟨Z829,(R u108 Z2250 108),Z3489,(R Z6524 u94 94)⟩,⟨Z1115,(R u116 Z2568 116),Z3840,(R (R Z6984 u94 94) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7062,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1178 85),(R u116 Z2677 116),(R Z4761 u8 8)⟩,⟨⟨Z406,(R (R Z7376 u104 104) u128 128),Z406,Z406⟩,(R u85 Z1487 85),(R u121 Z2940 121),Z5462⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z7685,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,(R u37 Z1881 37),Z3274,(R Z6306 u94 94)⟩,⟨(R Z930 u66 66),(R u111 (R u101 Z2317 101) 111),Z3604,Z6666⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7094 u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,(R u101 Z2732 101),(R Z4847 u8 8)⟩,⟨⟨(R u91 Z557 91),(R Z7433 u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1524,(R u57 (R u27 Z3003 27) 57),Z6042⟩,⟨⟨Z758,(R Z7815 u104 104),Z758,Z758⟩,Z1958,Z3378,(R Z6358 u94 94)⟩,⟨(R (R Z1014 u4 4) u52 52),Z2378,Z3690,Z6918⟩⟩,⟨⟨⟨(R Z272 u38 38),Z7160,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1307,Z2799,Z5086⟩,⟨⟨Z650,(R Z7501 u94 94),Z650,Z650⟩,(R u91 Z1592 91),(R u121 Z3132 121),(R Z6098 u128 128)⟩,⟨(R Z798 u8 8),(R u10 Z2124 10),Z3441,Z6488⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2451,Z3811,Z6947⟩⟩,⟨⟨⟨Z334,Z7314,Z334,Z334⟩,(R u91 Z1387 91),Z2843,Z5208⟩,⟨⟨Z680,(R Z7556 u128 128),Z680,Z680⟩,(R (R Z1656 u94 94) u128 128),Z3201,Z6238⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2262 108),Z3512,(R Z6605 u104 104)⟩,⟨(R u85 Z1127 85),Z2574,Z3861,(R (R Z6991 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7070,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1187 85),(R u116 Z2688 116),(R Z4772 u8 8)⟩,⟨⟨(R u65 Z443 65),Z7399,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1501,(R u121 Z2945 121),Z5601⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z7709 u94 94) u104 104),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,(R u101 Z1891 101),(R Z3286 u56 56),(R Z6320 u104 104)⟩,⟨(R u27 Z941 27),Z2332,Z3619,Z6702⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z7115,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,Z1239,(R u101 Z2740 101),(R (R Z4861 u8 8) u100 100)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z7442 u94 94),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u27 Z1558 27),(R u121 (R u91 Z3038 91) 121),Z6056⟩,⟨⟨Z764,(R Z7841 u128 128),Z764,Z764⟩,(R u37 (R u35 Z1970 35) 37),Z3385,Z6390⟩,⟨(R u116 (R u68 Z1025 68) 116),(R u111 Z2414 111),Z3696,Z6926⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7171 u128 128),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1354 u74 74) u94 94),Z2804,Z5100⟩,⟨⟨(R Z668 u69 69),Z7510,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1606,(R u121 Z3143 121),Z6114⟩,⟨(R Z803 u8 8),(R u98 Z2148 98),Z3447,(R Z6492 u128 128)⟩,⟨Z1107,(R u111 (R u108 Z2468 108) 111),Z3817,Z6956⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z7335 u104 104),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u27 Z1396 27),Z2856,(R Z5323 u56 56)⟩,⟨⟨(R u10 Z684 10),(R (R Z7635 u94 94) u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R Z3210 u94 94) u128 128),(R Z6250 u94 94)⟩,⟨Z883,(R u108 (R Z2274 u100 100) 108),Z3550,(R Z6617 u104 104)⟩,⟨Z1134,(R u116 Z2580 116),Z3880,(R (R Z7015 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z7079,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1193,(R u116 (R Z2697 u100 100) 116),(R Z4826 u8 8)⟩,⟨⟨(R u10 Z481 10),Z7408,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1505,(R u121 Z2975 121),(R Z5747 u56 56)⟩,⟨⟨Z729,(R Z7721 u94 94),Z729,Z729⟩,(R u101 Z1901 101),Z3323,Z6328⟩,⟨(R u91 Z970 91),Z2345,Z3645,Z6887⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),(R Z7122 u94 94),(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,Z1252,Z2753,(R Z4884 u8 8)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z7466 u104 104),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,(R u27 Z1565 27),(R (R Z3073 u44 44) u52 52),(R Z6072 u104 104)⟩,⟨(R u111 Z770 111),(R u111 (R u101 Z1999 101) 111),Z3412,(R Z6464 u104 104)⟩,⟨(R u116 Z1030 116),(R u111 Z2430 111),Z3743,Z6932⟩⟩,⟨⟨⟨Z300,(R Z7296 u94 94),Z300,Z300⟩,(R u27 Z1377 27),(R Z2827 u56 56),(R Z5123 u56 56)⟩,⟨⟨(R u10 Z672 10),(R Z7520 u94 94),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1626,Z3158,(R Z6138 u104 104)⟩,⟨Z819,(R u98 Z2160 98),Z3470,(R (R Z6504 u94 94) u104 104)⟩,⟨Z1111,(R Z2537 u97 97),Z3824,Z6976⟩⟩,⟨⟨⟨(R u68 Z384 68),(R (R Z7345 u94 94) u104 104),(R u68 Z384 68),(R u68 Z384 68)⟩,(R u91 Z1422 91),(R u116 Z2898 116),Z5436⟩,⟨⟨(R u10 Z688 10),(R (R Z7642 u94 94) u128 128),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),Z3252,Z6270⟩,⟨Z894,(R u37 Z2285 37),Z3578,(R Z6622 u104 104)⟩,⟨Z1148,Z2585,Z3888,Z7034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7056,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1175 85),(R Z2646 u99 99),(R Z4756 u8 8)⟩,⟨⟨Z393,(R Z7371 u104 104),Z393,Z393⟩,(R u91 Z1428 91),(R u121 Z2935 121),Z5452⟩,⟨⟨Z701,Z7675,Z701,Z701⟩,(R (R (R (R Z1844 u4 4) u34 34) u44 44) u52 52),Z3267,Z6302⟩,⟨Z906,(R u101 Z2311 101),Z3601,(R (R Z6628 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7087 u104 104),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R Z1224 u8 8) u56 56),(R u37 Z2706 37),(R Z4838 u8 8)⟩,⟨⟨(R u91 Z544 91),Z7428,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,(R u121 Z2980 121),(R Z5871 u56 56)⟩,⟨⟨Z751,(R Z7805 u104 104),Z751,Z751⟩,(R u101 Z1939 101),Z3373,(R Z6346 u128 128)⟩,⟨Z989,(R Z2355 u38 38),Z3666,Z6898⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z7149 u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u121 (R u91 Z1293 91) 121),(R Z2778 u38 38),Z5058⟩,⟨⟨Z640,Z7486,Z640,Z640⟩,(R u91 Z1585 91),(R u57 Z3111 57),Z6090⟩,⟨Z787,(R u121 Z2096 121),Z3420,Z6482⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2435,Z3756,Z6943⟩⟩,⟨⟨⟨Z326,(R Z7306 u128 128),Z326,Z326⟩,(R u91 Z1383 91),Z2839,Z5146⟩,⟨⟨(R u10 Z677 10),(R (R Z7545 u104 104) u128 128),(R u10 Z677 10),(R u10 Z677 10)⟩,(R Z1653 u94 94),Z3178,Z6233⟩,⟨Z830,(R u108 Z2252 108),Z3491,(R Z6526 u94 94)⟩,⟨(R u85 Z1122 85),(R u116 (R u98 Z2570 98) 116),Z3841,(R Z6986 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z7065,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,Z1183,(R u116 Z2678 116),(R Z4766 u8 8)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z7385,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u85 Z1488 85),(R u121 Z2941 121),Z5488⟩,⟨⟨(R Z719 u74 74),(R Z7686 u128 128),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u37 Z1885 37),Z3277,(R Z6308 u94 94)⟩,⟨(R Z932 u66 66),(R u101 Z2320 101),Z3613,Z6668⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7107 u94 94),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1236,(R u101 Z2734 101),(R Z4852 u8 8)⟩,⟨⟨Z560,(R (R Z7436 u94 94) u104 104),Z560,Z560⟩,Z1525,(R u57 (R u27 Z3012 27) 57),Z6044⟩,⟨⟨(R u111 Z759 111),(R (R Z7816 u104 104) u128 128),(R u111 Z759 111),(R u111 Z759 111)⟩,(R u37 (R u35 Z1959 35) 37),Z3380,(R Z6370 u104 104)⟩,⟨(R u68 Z1018 68),Z2379,Z3691,Z6920⟩⟩,⟨⟨⟨Z287,Z7161,Z287,Z287⟩,(R u10 Z1321 10),Z2801,Z5089⟩,⟨⟨Z656,(R Z7504 u104 104),Z656,Z656⟩,(R u91 Z1596 91),(R u121 Z3136 121),(R Z6100 u128 128)⟩,⟨(R Z799 u8 8),(R (R Z2138 u34 34) u44 44),Z3443,(R Z6489 u128 128)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2455,Z3813,(R Z6948 u94 94)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z7317,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1390 91),Z2850,Z5209⟩,⟨⟨Z681,Z7564,Z681,Z681⟩,(R Z1657 u128 128),(R (R Z3206 u94 94) u128 128),Z6240⟩,⟨(R u65 Z866 65),(R u108 Z2265 108),Z3539,(R Z6606 u104 104)⟩,⟨(R u85 Z1128 85),(R u98 Z2577 98),Z3866,(R Z7010 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z7071 u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,(R u85 Z1188 85),(R u116 (R Z2694 u100 100) 116),(R Z4802 u8 8)⟩,⟨⟨(R u65 Z450 65),(R Z7400 u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1502,(R u57 Z2947 57),Z5606⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z7710 u94 94) u104 104),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u101 Z1892 101),Z3317,Z6325⟩,⟨(R u27 Z945 27),Z2333,Z3620,Z6704⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z7116,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,Z1242,(R u101 (R u85 Z2742 85) 101),(R (R (R Z4864 u8 8) u56 56) u100 100)⟩,⟨⟨(R u68 Z596 68),(R (R Z7443 u94 94) u128 128),(R u68 Z596 68),(R u68 Z596 68)⟩,(R u27 Z1559 27),(R u121 (R u91 Z3040 91) 121),(R Z6058 u94 94)⟩,⟨⟨(R u111 Z765 111),(R Z7842 u128 128),(R u111 Z765 111),(R u111 Z765 111)⟩,(R u37 (R u35 Z1971 35) 37),Z3386,(R Z6450 u94 94)⟩,⟨(R u68 Z1027 68),(R u111 Z2425 111),Z3713,Z6929⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7172 u128 128),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1356 u74 74) u94 94),Z2805,Z5104⟩,⟨⟨(R Z669 u69 69),(R Z7511 u128 128),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1620,(R u121 Z3144 121),Z6122⟩,⟨Z805,(R u108 (R u98 Z2154 98) 108),Z3449,(R (R Z6501 u94 94) u104 104)⟩,⟨Z1108,(R u108 Z2474 108),Z3818,Z6957⟩⟩,⟨⟨⟨(R Z352 u69 69),Z7340,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1399 27),Z2858,Z5420⟩,⟨⟨Z685,(R Z7637 u94 94),Z685,Z685⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z3211,(R Z6252 u94 94)⟩,⟨Z885,(R u108 (R Z2275 u100 100) 108),Z3551,(R Z6618 u104 104)⟩,⟨Z1137,(R u116 (R u98 Z2581 98) 116),Z3881,Z7024⟩⟩⟩,⟨⟨⟨⟨Z88,Z7080,Z88,Z88⟩,Z1194,(R u116 (R Z2698 u100 100) 116),(R Z4827 u8 8)⟩,⟨⟨(R u10 Z482 10),Z7409,(R u10 Z482 10),(R u10 Z482 10)⟩,Z1506,(R u121 Z2976 121),(R Z5748 u56 56)⟩,⟨⟨Z732,(R (R Z7722 u94 94) u128 128),Z732,Z732⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3327,Z6338⟩,⟨(R u91 Z977 91),(R Z2350 u38 38),Z3651,Z6889⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7125 u94 94),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u57 (R u27 Z1267 27) 57),Z2758,(R Z4887 u8 8)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z7467 u104 104) u128 128),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,(R u27 Z1566 27),(R u116 (R u108 Z3092 108) 116),Z6077⟩,⟨Z771,(R u101 Z2000 101),Z3413,Z6469⟩,⟨(R u116 (R u68 Z1031 68) 116),(R u111 Z2431 111),Z3745,Z6934⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z7299 u104 104),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1378 91),(R Z2829 u56 56),Z5125⟩,⟨⟨Z673,(R (R Z7521 u94 94) u128 128),Z673,Z673⟩,Z1629,Z3166,Z6146⟩,⟨Z825,Z2170,Z3472,(R Z6510 u94 94)⟩,⟨Z1112,Z2541,Z3825,Z6979⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z7347 u94 94),(R u68 Z385 68),(R u68 Z385 68)⟩,(R u91 Z1423 91),(R (R Z2909 u104 104) u128 128),(R Z5439 u56 56)⟩,⟨⟨(R u10 Z689 10),(R Z7661 u104 104),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u35 Z1773 35),(R u111 Z3253 111),Z6272⟩,⟨Z898,(R Z2299 u47 47),Z3579,(R Z6624 u104 104)⟩,⟨Z1154,(R u98 Z2587 98),Z3891,(R Z7035 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7057 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u85 Z1176 85),(R u116 Z2674 116),(R Z4757 u8 8)⟩,⟨⟨(R u68 Z396 68),(R Z7374 u104 104),(R u68 Z396 68),(R u68 Z396 68)⟩,Z1447,(R u121 Z2937 121),Z5457⟩,⟨⟨Z706,Z7676,Z706,Z706⟩,(R u37 Z1879 37),Z3268,Z6304⟩,⟨Z908,(R u111 (R u101 Z2313 101) 111),Z3602,Z6662⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7089,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R Z1225 u8 8) u56 56),(R u37 Z2708 37),(R Z4842 u8 8)⟩,⟨⟨(R u91 Z546 91),Z7431,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1516,(R u121 Z2981 121),Z6030⟩,⟨⟨(R u111 Z754 111),(R Z7806 u104 104),(R u111 Z754 111),(R u111 Z754 111)⟩,(R u101 Z1940 101),Z3375,(R Z6348 u128 128)⟩,⟨Z990,Z2376,Z3670,(R Z6900 u128 128)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z7150 u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2779 u38 38) u56 56),Z5059⟩,⟨⟨Z642,(R Z7487 u128 128),Z642,Z642⟩,(R u91 Z1590 91),(R u57 Z3117 57),Z6092⟩,⟨Z793,(R Z2112 u97 97),Z3436,Z6484⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2449,Z3763,Z6944⟩⟩,⟨⟨⟨Z331,Z7308,Z331,Z331⟩,(R u91 Z1384 91),Z2840,(R Z5156 u100 100)⟩,⟨⟨(R u10 Z678 10),Z7554,(R u10 Z678 10),(R u10 Z678 10)⟩,(R (R Z1654 u94 94) u128 128),Z3181,Z6234⟩,⟨(R u1 Z833 1),(R u108 Z2253 108),Z3495,(R (R Z6530 u94 94) u128 128)⟩,⟨(R u85 Z1124 85),(R u116 Z2571 116),Z3854,(R Z6989 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7067 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,(R u116 Z2684 116),(R Z4770 u8 8)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z7387 u128 128),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u85 Z1493 85),(R u121 Z2942 121),(R Z5504 u56 56)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z7687 u128 128),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3280,(R Z6318 u104 104)⟩,⟨(R Z933 u66 66),(R u101 Z2322 101),Z3614,(R Z6670 u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7110 u104 104),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1237,(R u101 (R u85 Z2736 85) 101),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z565,(R Z7438 u94 94),Z565,Z565⟩,Z1526,(R u57 (R u27 Z3014 27) 57),Z6048⟩,⟨⟨(R u111 Z760 111),(R (R Z7817 u104 104) u128 128),(R u111 Z760 111),(R u111 Z760 111)⟩,(R u37 Z1961 37),Z3382,Z6378⟩,⟨(R u116 Z1019 116),Z2380,Z3692,(R Z6921 u94 94)⟩⟩,⟨⟨⟨Z289,(R Z7162 u128 128),Z289,Z289⟩,(R u10 Z1324 10),Z2802,Z5091⟩,⟨⟨Z660,Z7506,Z660,Z660⟩,(R u91 Z1597 91),(R u121 Z3138 121),Z6106⟩,⟨(R Z801 u8 8),(R u108 Z2144 108),Z3445,(R Z6490 u128 128)⟩,⟨Z1095,(R u111 (R u108 Z2462 108) 111),Z3814,(R Z6951 u104 104)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z7318,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1393 91),Z2853,Z5236⟩,⟨⟨(R u10 Z682 10),(R Z7565 u128 128),(R u10 Z682 10),(R u10 Z682 10)⟩,(R (R Z1658 u94 94) u128 128),(R (R Z3208 u94 94) u128 128),Z6246⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R Z2271 u100 100) 108),Z3545,(R Z6607 u104 104)⟩,⟨(R u85 Z1131 85),(R u116 Z2578 116),Z3868,(R Z7013 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z7074 u104 104),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1189 85),(R u116 Z2695 116),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨(R u10 Z469 10),(R Z7403 u104 104),(R u10 Z469 10),(R u10 Z469 10)⟩,Z1503,(R u57 Z2951 57),(R Z5648 u56 56)⟩,⟨⟨Z724,(R (R (R Z7711 u94 94) u104 104) u128 128),Z724,Z724⟩,(R u101 Z1895 101),Z3319,Z6326⟩,⟨(R u27 Z947 27),Z2339,Z3642,(R Z6706 u128 128)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),(R Z7117 u128 128),(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,Z1243,(R u101 (R u85 Z2745 85) 101),(R Z4876 u8 8)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z7462 u104 104),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,(R u27 Z1560 27),(R u121 (R u91 Z3041 91) 121),(R Z6070 u104 104)⟩,⟨⟨(R u111 Z766 111),(R Z7852 u128 128),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u37 Z1974 37),Z3388,(R Z6452 u94 94)⟩,⟨(R u116 Z1028 116),(R u111 Z2427 111),Z3739,Z6930⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7293,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1357 u74 74),Z2806,Z5116⟩,⟨⟨(R Z670 u69 69),(R (R Z7514 u94 94) u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1621,(R u121 Z3150 121),Z6124⟩,⟨Z815,(R u108 Z2155 108),Z3465,(R (R Z6502 u94 94) u104 104)⟩,⟨Z1109,(R u121 Z2516 121),Z3820,(R Z6971 u94 94)⟩⟩,⟨⟨⟨(R u68 Z380 68),Z7341,(R u68 Z380 68),(R u68 Z380 68)⟩,(R u27 Z1402 27),(R u116 Z2886 116),Z5431⟩,⟨⟨Z686,(R Z7640 u94 94),Z686,Z686⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R Z3234 u47 47),(R Z6262 u104 104)⟩,⟨Z887,Z2276,Z3572,(R Z6619 u104 104)⟩,⟨Z1140,(R u116 Z2582 116),Z3883,Z7025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z7081 u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1199,(R u116 (R Z2699 u100 100) 116),(R Z4831 u8 8)⟩,⟨⟨(R u10 Z484 10),(R Z7410 u128 128),(R u10 Z484 10),(R u10 Z484 10)⟩,Z1507,(R u121 Z2977 121),(R Z5749 u56 56)⟩,⟨⟨Z735,(R Z7730 u94 94),Z735,Z735⟩,(R u101 (R u98 Z1936 98) 101),Z3337,Z6340⟩,⟨(R u91 Z980 91),(R Z2351 u38 38),Z3652,(R Z6890 u94 94)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7126 u94 94),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u57 (R u27 Z1269 27) 57),(R (R Z2774 u38 38) u56 56),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨Z618,Z7476,Z618,Z618⟩,(R u27 Z1572 27),(R u116 (R u108 Z3098 108) 116),Z6078⟩,⟨Z777,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3415,Z6470⟩,⟨(R u116 Z1033 116),(R u111 Z2432 111),Z3746,(R Z6935 u94 94)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z7301,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1379 91),(R Z2830 u56 56),Z5131⟩,⟨⟨Z674,(R Z7540 u104 104),Z674,Z674⟩,Z1631,Z3172,Z6148⟩,⟨Z826,(R u111 (R u108 Z2197 108) 111),Z3475,(R Z6512 u94 94)⟩,⟨Z1113,Z2548,Z3830,Z6980⟩⟩,⟨⟨⟨Z387,(R Z7350 u94 94),Z387,Z387⟩,(R u91 Z1424 91),(R u57 Z2929 57),Z5441⟩,⟨⟨(R u10 Z690 10),(R Z7664 u104 104),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u35 (R Z1787 u33 33) 35),(R u111 Z3257 111),Z6282⟩,⟨Z899,(R u111 (R u101 Z2304 101) 111),Z3593,(R (R Z6625 u104 104) u128 128)⟩,⟨Z1156,Z2594,(R Z4751 u8 8),(R Z7036 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18792 ok18792)
