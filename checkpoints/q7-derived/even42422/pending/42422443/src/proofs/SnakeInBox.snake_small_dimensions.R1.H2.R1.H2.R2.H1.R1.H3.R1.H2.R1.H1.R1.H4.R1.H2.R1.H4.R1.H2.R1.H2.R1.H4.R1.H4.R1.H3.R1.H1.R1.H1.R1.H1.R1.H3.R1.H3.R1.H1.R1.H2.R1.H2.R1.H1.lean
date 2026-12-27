import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 129754184122416) (lf 57349)) (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 9150621013826612281444) (lf 1925259) (lf 1925259)) (node (lf 139104127639781) (lf 8707745983091911983112) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2195484) (lf 3375473) (lf 1071960072789737532) (lf 2195484)) (node (lf 12685090997) (lf 15302459492) (lf 12685090997) (lf 12685090997)) (node (lf 6510272597) (lf 1112492472388780058) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 936845484885409806) (lf 2056419) (lf 2056419))) (node (node (lf 2214830107) (lf 864774700667502616) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311925) (lf 1116987276057837596) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 135801497763888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889607277) (lf 8781442897289941483546) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1017911383462019235) (lf 107214464221236) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 125357748748388) (lf 141300197744817) (lf 141300197744817)) (node (lf 8707908163813707907236) (lf 720650709317566472) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 116061638501487749844697152) (lf 8191237162221244547104) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335435) (lf 3547567) (lf 140750642741316) (lf 1335435)) (node (lf 129754184655012) (lf 117658348077086) (lf 129754184655012) (lf 129754184655012)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 9445732839631948070920) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537345157) (lf 3391869) (lf 9445732872617296904260) (lf 10537345157)) (node (lf 1466535) (lf 126459138850916) (lf 1466535) (lf 1466535)) (node (lf 1827035) (lf 936836688792412192) (lf 1827035) (lf 1827035)) (node (lf 7852564533) (lf 114354578571278) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 85771236016156) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557073053) (lf 8265105201110486532124) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490641) (lf 936856482619195460) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249050813) (lf 1062934181703106586) (lf 17249050813) (lf 17249050813))) (node (node (lf 99517413499013) (lf 1116999922857476160) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 109962840637486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 693629114103578632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1157563659344150720) (lf 8781650066171335786528) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1613957) (lf 3178833) (lf 129757942218856) (lf 1613957)) (node (lf 130853696299174) (lf 12483657786) (lf 130853696299174) (lf 130853696299174)) (node (lf 123709085556937) (lf 1044909887320383496) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 738678302235164686) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893331) (lf 11275427880) (lf 1062977062656868422) (lf 10268893331)) (node (lf 8120639529) (lf 94568201453592) (lf 8120639529) (lf 8120639529)) (node (lf 16980385997) (lf 936838887815667748) (lf 16980385997) (lf 16980385997)) (node (lf 2040055) (lf 1071984262045827086) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 878307491728326696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 864785697058848798) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 114357195898950) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358756543) (lf 90170691190816) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11342766215) (lf 117660831318102) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 1144019866925006912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 6493992579054663139336) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162383) (lf 792723699068698660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972293469052932) (lf 3457381) (lf 1062946276331012144) (lf 1188972293469052932)) (node (lf 864788446912544936) (lf 13423247412) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852433477) (lf 114361222430734) (lf 7852433477) (lf 7852433477)) (node (lf 70926083956785) (lf 999889283538255886) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10805780617) (lf 14362894422) (lf 9445795937305731367006) (lf 10805780617)) (node (lf 105016045559963) (lf 1116976278525575192) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 13960110160) (lf 52232909938719) (lf 52232909938719)) (node (lf 8523849851) (lf 96767358402586) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954585) (lf 123156846174304) (lf 123705863954585) (lf 123705863954585)) (node (lf 9371810785588751483038) (lf 9150611973642008690728) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425509) (lf 1112519963803762768) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743073) (lf 130852622024736) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 89464347826477860678582308) (lf 126456924340326) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876623) (lf 136352864600176) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 130851011411976) (lf 8255299691) (lf 8255299691)) (node (lf 3309861) (lf 1153011673150832676) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 114361826410556) (lf 548871)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513101) (lf 1144040757645934694) (lf 15906513101) (lf 15906513101)) (node (lf 130307497500845) (lf 999873890375745544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1216014783430647814) (lf 3359091) (lf 1044942872669372484) (lf 1216014783430647814)) (node (lf 16443220149) (lf 16913072252) (lf 16443220149) (lf 16443220149)) (node (lf 6510272537) (lf 1112516661644951578) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 1071953475719790606) (lf 1859763) (lf 1859763))) (node (node (lf 10805813403) (lf 83572212760600) (lf 10805813403) (lf 10805813403)) (node (lf 11658900736126696718364) (lf 9371783744745506291740) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838175) (lf 1044931877552939056) (lf 8657838175) (lf 8657838175)) (node (lf 14020102025499227619388) (lf 8707709964190497603610) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557105825) (lf 116559776186452) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 74771488423944) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 9445615759235775758368) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597603) (lf 3293509) (lf 15838576710) (lf 1597603)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 882803942382665736) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 9445804897225986129928) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295441541) (lf 3383707) (lf 8781713136357328388164) (lf 14295441541)) (node (lf 2023615) (lf 136354877866086) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 1112516662047604768) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 130849266253838) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 1134992877333479452) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 9150593952646429409308) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101206689) (lf 999906877402497092) (lf 15101206689) (lf 15101206689)) (node (lf 16980484285) (lf 8560226083593100328986) (lf 16980484285) (lf 16980484285))) (node (node (lf 8412526040113757855906) (lf 123158725681248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 1135006070466281524) (lf 1728707) (lf 1728707)) (node (lf 57731273498665) (lf 8781343808202534502408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 9445804910420125663264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 140753461313646) (lf 4764803079)) (node (lf 1450033) (lf 15033794656) (lf 1450033) (lf 1450033)) (node (lf 123159329751244) (lf 1153057303420731400) (lf 123159329751244) (lf 123159329751244)) (node (lf 70926084202577) (lf 87965628104718) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429642899) (lf 11678081070) (lf 1153051255569743942) (lf 14429642899)) (node (lf 12416622745) (lf 1008916277895102488) (lf 12416622745) (lf 12416622745)) (node (lf 1008926177527169180) (lf 1044933530847346724) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 2039929) (lf 1153052355081388046) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 1035935127954047016) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 1144024267119116318) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971973) (lf 127555362160710) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106302) (lf 8191093047033168429088) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745419399) (lf 123154631360608) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 1035945575461994582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 8191093033839028895752) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293455) (lf 7231970443788607258660) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 8707800048277673082928) (lf 92919001325701)) (node (lf 434227) (lf 13423296570) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 135805256138766) (lf 16443416773) (lf 16443416773)) (node (lf 1007733) (lf 11811553294) (lf 1007733) (lf 1007733))) (node (node (lf 828750302635278472) (lf 15302418532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 8412426952121298173980) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 15570722920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 114359544709146) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454621) (lf 13087637616) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 837768498280611892) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081112293) (lf 1044957167327445086) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590881) (lf 7674638256163890004000) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 89464347826477860678565896) (lf 136348770959472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679555) (lf 9150548947436481200212) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 7674638242969750470664) (lf 16040943843) (lf 16040943843)) (node (lf 3359023) (lf 9445669804630327558180) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 130854501072956) (lf 1204357)) (node (lf 8560118005452542083208) (lf 123155772080156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695823) (lf 9372081032898448162936) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 8191291192222633558024) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237139) (lf 3375481) (lf 8191291225207982391364) (lf 1237139)) (node (lf 516135) (lf 123159664394326) (lf 516135) (lf 516135)) (node (lf 8120868889) (lf 16577200160) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 1044938474622779406) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 756690508633669660) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472891) (lf 9371810766343270563868) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 1112518862144634928) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980599021) (lf 8191237158922709663770) (lf 16980599021) (lf 16980599021))) (node (node (lf 99517413499043) (lf 109964048818240) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695665) (lf 123156845953120) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 1062924286097997832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751809) (lf 1062937480237989920) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 127557308317776) (lf 4630585349)) (node (lf 61026049777679) (lf 105564391079976) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 936823494652878856) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983726) (lf 882790193923571726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848893111255172) (lf 3539327) (lf 1044949469739221062) (lf 954848893111255172)) (node (lf 9076653869361316282518) (lf 138555109113976) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 792723697793630244) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 1062963868517138446) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 107212987826206) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 9371972895929856196636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 1044942873676283972) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 8560289133987883630618) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855876) (lf 13423370352) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1459221259480481796) (lf 963880284305670208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 720650711867850760) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 11006427172) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3211615) (lf 8191237171017337569328) (lf 4765048839)) (node (lf 62126769446953) (lf 16912842876) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 1466382) (lf 6107603027) (lf 6107603027)) (node (lf 62129722695761) (lf 1062937480237678606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 12483387450) (lf 8707908152260916215888) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 7896161310237346398232) (lf 16711688377) (lf 16711688377)) (node (lf 1135030265628426396) (lf 12013928496) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 141303956283625) (lf 8560009910810986151962) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53330676293661) (lf 1144021519011135528) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 963880282695057448) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 140749501890630) (lf 59930162274341) (lf 59930162274341)) (node (lf 2105473) (lf 96767761055776) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 1144031966519083094) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 96766150443016) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490079) (lf 7674728330355460833316) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900803497552822404) (lf 3195245) (lf 8781650074967428808752) (lf 900803497552822404)) (node (lf 1482931) (lf 117660629778496) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 135805524606990) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 13959299086) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142098) (lf 1597552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 8486258964412544385052) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 15972810803) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 130852219371546) (lf 16980598971) (lf 16980598971))) (node (node (lf 8265006124671624773784) (lf 139651064365182) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96716463925156082222497824) (lf 1135009372222488634) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134705812644005) (lf 1112519964743286878) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889394241) (lf 8781442900588476366880) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 97318121824393) (lf 1135043458626453624) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 9371954913417183887446) (lf 1695939) (lf 1695939)) (node (lf 62129722712165) (lf 8781442887394336833544) (lf 62129722712165) (lf 62129722712165)) (node (lf 3506479) (lf 9445795905419894161444) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 122058944790596) (lf 1204359)) (node (lf 130304007577765) (lf 139648446742556) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 720650715156185096) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 9445669789237164769288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 3473785) (lf 9445669822222513602628) (lf 14161207443)) (node (lf 1515687) (lf 15033303136) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 1112496870838009888) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 1044942872669356046) (lf 8389566565) (lf 8389566565))) (node (node (lf 1548445) (lf 954870333855924252) (lf 1548445) (lf 1548445)) (node (lf 139100906021037) (lf 1144024266984898588) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 1112516663926652988) (lf 70925010214945) (lf 70925010214945)) (node (lf 17249050869) (lf 9445615755937240875034) (lf 17249050869) (lf 17249050869))) (node (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595545776) (lf 136350985551984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365787996386) (lf 84671522357256) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 1157564759124410560) (lf 8707800039481580060704) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1122437) (lf 3162443) (lf 127558247841886) (lf 1122437)) (node (lf 131403519221927) (lf 11275206696) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756686) (lf 999873890375589896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372022478413690945710) (lf 1044919782924828686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519273092) (lf 10470121500) (lf 1044957166320730182) (lf 954862087519273092)) (node (lf 8120639541) (lf 8264843990133075312664) (lf 8120639541) (lf 8120639541)) (node (lf 16980336853) (lf 882795694904606756) (lf 16980336853) (lf 16980336853)) (node (lf 991351) (lf 1062971565098647566) (lf 991351) (lf 991351))) (node (node (lf 855771900802187414) (lf 1144021518340046878) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 1134992876326748188) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789603) (lf 1112519962998456388) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985951) (lf 8707908122574102265882) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6912548903) (lf 116557561593940) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 9371954901322555981888) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 8707583853505326350344) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3342687) (lf 9445615768031868780592) (lf 1122313)) (node (lf 97318524526761) (lf 11677859886) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 135802839924750) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 792723697592205326) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410057) (lf 1638539) (lf 8707908159957497610334) (lf 3825410057)) (node (lf 1531963) (lf 963853890657894424) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 16577495108) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153058410315284664) (lf 7231862351899992031258) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225564) (lf 105564660129856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 1117002670025932840) (lf 17114325179) (lf 17114325179)) (node (lf 107598678058756990325784612) (lf 1044949474772582480) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841345) (lf 114359947362336) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786647049) (lf 125357412712548) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 125357748256868) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939)) (node (lf 3326241) (lf 9445615761434799013924) (lf 3326241) (lf 3326241)))) (node (node (node (lf 900812294652502148) (lf 3211631) (lf 882808885755805756) (lf 900812294652502148)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 135254830145746) (lf 140754065293326) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007219) (lf 15972810766) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 16913031292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 810742501396086812) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 17181892736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846250171) (lf 7674638252865355120666) (lf 16846250171) (lf 16846250171))) (node (node (lf 10699552943005363372067) (lf 1116999921649516590) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115691421873) (lf 1116998272247857216) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497435301) (lf 1071984266676387944) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926084087873) (lf 8707709967489032486944) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 97318121808009) (lf 95667712540696) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794243) (lf 1144037459111051360) (lf 1794243) (lf 1794243)) (node (lf 1639371844329750628) (lf 882780298453483528) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309873) (lf 11811733552) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 140749300564016) (lf 155653)) (node (lf 101716705222793) (lf 86871887822876) (lf 101716705222793) (lf 101716705222793)) (node (lf 8634058124478226382986) (lf 1117018059967430756) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127639725) (lf 8781532959386884407304) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17985404932) (lf 3441009) (lf 8781695117560772362300) (lf 17985404932)) (node (lf 12416622757) (lf 15436677222) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 882790197346467866) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 999895880608120846) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 963877532842246168) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 9297942725255005323292) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 1112503468981616688) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492541) (lf 7231970438291049119770) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1351717) (lf 1116999922052169780) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 13423181936) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003056068993060733092) (lf 738665108095483912) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304359002361) (lf 8560172043696106668064) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597579) (lf 3178821) (lf 13959299142) (lf 1597579)) (node (lf 129754989985965) (lf 123155906297886) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989263) (lf 16577003528) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 8707908112678497615880) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12147990681) (lf 3416479) (lf 8707908145663846449220) (lf 12147990681)) (node (lf 1466519) (lf 15301738596) (lf 1466519) (lf 1466519)) (node (lf 1794259) (lf 936836691409895456) (lf 1794259) (lf 1794259)) (node (lf 7852433461) (lf 122052099489806) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165839) (lf 107212853608476) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 9150548916650155622428) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025113761) (lf 1112503470323793988) (lf 123710025113761) (lf 123710025113761)) (node (lf 16980549869) (lf 1071941381092065306) (lf 16980549869) (lf 16980549869))) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1116988373153480750) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 7674539163777948139528) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8707908125872637149216) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 130857453863016) (lf 13221798021)) (node (lf 130854635831471) (lf 12886310976) (lf 130854635831471) (lf 130854635831471)) (node (lf 1008921229322191048) (lf 1044909888327450632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202601) (lf 10737680398) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671562903) (lf 13087604776) (lf 1071984262045827142) (lf 10671562903)) (node (lf 8120639513) (lf 1116987275789402136) (lf 8120639513) (lf 8120639513)) (node (lf 16980385949) (lf 936847139790258212) (lf 16980385949) (lf 16980385949)) (node (lf 2089207) (lf 1153049056546455566) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 109962438205480) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 1008900885134966814) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 135803645329478) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 6493992592248802672672) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503532199) (lf 1117010368419266646) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504854511682) (lf 9298276011418640646208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608430249) (lf 7231862342004387381256) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211535) (lf 7674638258362913259556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001325703) (lf 3539301) (lf 1071953475719970864) (lf 92919001325703)) (node (lf 97318457409704) (lf 12080513076) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916741) (lf 135803645329422) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279995991999184944) (lf 1062939679260966926) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12416458905) (lf 15033524320) (lf 9445804944504986124382) (lf 12416458905)) (node (lf 138001528627387) (lf 7084261378811794538524) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364451359) (lf 16577593424) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615707) (lf 103364428267546) (lf 8389615707) (lf 8389615707))) (node (node (lf 123708011454623) (lf 123158389948512) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 1035920280788975656) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 1153035865829670992) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023743041) (lf 140748226822176) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 89464347790445215167578120) (lf 1117019164512288870) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876635) (lf 138551887888496) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 140746616209416) (lf 16040960235) (lf 16040960235)) (node (lf 3375401) (lf 8191291207615796346916) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 122058407919676) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 13423050780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679557) (lf 1135043453861691504) (lf 1679557) (lf 1679557)) (node (lf 1135037413930598604) (lf 1044909887320539144) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1216014783430770703) (lf 3391859) (lf 1062957271447289924) (lf 1216014783430770703)) (node (lf 16443154597) (lf 17047289982) (lf 16443154597) (lf 16443154597)) (node (lf 8120885273) (lf 1112479278651703328) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 882808885621522446) (lf 1728691) (lf 1728691))) (node (node (lf 10805813403) (lf 107212585173016) (lf 10805813403) (lf 10805813403)) (node (lf 106115557187765) (lf 900825489059872796) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338081) (lf 1044933531652653104) (lf 6510338081) (lf 6510338081)) (node (lf 141304224768237) (lf 8781496940485470027802) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552483) (lf 107214866874426) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728433) (lf 1117009267364134996) (lf 141300197728433) (lf 141300197728433)) (node (lf 61029942616135) (lf 936823494652575752) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 936836688792567840) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 15972810822) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 139648580960286) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 1112496869227397128) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 738675003700232206) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670937) (lf 3408255) (lf 9445795923012080205892) (lf 14295670937)) (node (lf 1368215) (lf 16643981424) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 1153019921635999776) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 140746078863374) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 1135014318951071772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 9371954881531346681884) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821409) (lf 1112511166905303108) (lf 17248821409) (lf 17248821409)) (node (lf 9445872513900345131196) (lf 8707800036183045177370) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412490009117514285188) (lf 125357748936804) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 864793390553235514) (lf 1859779) (lf 1859779)) (node (lf 66528037642343) (lf 6051252706886319079432) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3227993) (lf 7231970450385677025328) (lf 1543626759)) (node (lf 35737416622121) (lf 15302230116) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329751240) (lf 135800423710734) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926084202545) (lf 936836688792256526) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 13087653934) (lf 8560289163674697580624) (lf 10671546503)) (node (lf 16711622837) (lf 1035937875659374616) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266031145116) (lf 1062947929356861476) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 8658034793) (lf 87971265249306) (lf 8658034793) (lf 8658034793))) (node (node (lf 35736342749209) (lf 107213658914856) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 94569275195432) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971941) (lf 127551335628870) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099733975230) (lf 8707601881097975398432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503581351) (lf 123158389456992) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 117661166862422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835670185) (lf 8707601867903835865096) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326223) (lf 846766894597242916) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 8781587024572645507120) (lf 110511187370117)) (node (lf 483379) (lf 12483166266) (lf 483379) (lf 483379)) (node (lf 1745093) (lf 129749620252686) (lf 1745093) (lf 1745093)) (node (lf 958563) (lf 12616957966) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 15436177510) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9371657643955939688476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 15570231400) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833147) (lf 122056126218266) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454617) (lf 136350985707640) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 864790096044884020) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307766132933) (lf 1112516666208354398) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 8191147090228696973344) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 97318121824421) (lf 136352529055856) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794253) (lf 9150593983432754987092) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 8191147077034557440008) (lf 16846282987) (lf 16846282987)) (node (lf 3408175) (lf 8707863092075386617892) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 140750105870396) (lf 1335429)) (node (lf 8560118009301034123400) (lf 125354795368476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465223) (lf 98415417606152) (lf 5436465223) (lf 5436465223)) (node (lf 9298226494919463764140) (lf 8560226073697495678984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 3408249) (lf 8560226106682844512324) (lf 1269907)) (node (lf 93696104730989123072213014) (lf 14362214486) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967193) (lf 882793492458659872) (lf 8120967193) (lf 8120967193)) (node (lf 8121131109) (lf 107756837699598) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894365) (lf 109961632899100) (lf 12684894365) (lf 12684894365)) (node (lf 103916399665325) (lf 1026930676673052700) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838161) (lf 1112519961656279088) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180221) (lf 8560172040397571784730) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905692565667) (lf 954870336271843392) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 1117015864433901664) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214755541699262988326) (lf 1071931485486956552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224555201) (lf 1153009474127577120) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 303109) (lf 3260743) (lf 129756331606096) (lf 303109)) (node (lf 61027123585039) (lf 13423149096) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513271053890756686) (lf 936847137911209992) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1076488969238724782) (lf 84667093172238) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087519273106) (lf 3309953) (lf 1062963868517138502) (lf 954862087519273106)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (node (lf 15101288661) (lf 792723702357032996) (lf 15101288661) (lf 15101288661)) (node (lf 16443547861) (lf 1071971067906097166) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326807) (lf 1116979578335592478) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 1035913683719208988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 1112516664463523908) (lf 7181492323) (lf 7181492323)) (node (lf 115457138711704186634616894) (lf 8707863086577828479002) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 136352864755832) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 109964048597056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454227497) (lf 7674566185375712411656) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326217) (lf 114360215797796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3244383) (lf 8560172052492199690288) (lf 10134560903)) (node (lf 1369155862660497448) (lf 17047060606) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14430150867) (lf 135801497583630) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 1071944679626637326) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 13087752250) (lf 8781695128555888640080) (lf 1253401)) (node (lf 12416524441) (lf 8265096191712208519192) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 16577331248) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 8707583863400931000346) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293657) (lf 95669055479854) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 1026930677478359080) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280644) (lf 140754065293382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841401) (lf 103364830920736) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 26940786663461) (lf 1144037459983581280) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 123158725001312) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 103363220307976) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178785) (lf 8191237164420267802660) (lf 3178785) (lf 3178785)))) (node (node (node (lf 900812293645844612) (lf 3244397) (lf 8707908134668730171440) (lf 900812293645844612)) (node (lf 1532083) (lf 123158187999296) (lf 1532083) (lf 1532083)) (node (lf 5839151175) (lf 130853897093134) (lf 5839151175) (lf 5839151175)) (node (lf 2056437) (lf 14898937870) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 16644137080) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026805) (lf 756690506821730332) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025097375) (lf 15973376110) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816747) (lf 140747824168986) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880453079196) (lf 878307492130979886) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241712) (lf 109964049088576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108474179749) (lf 1153043562411065438) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926621089889) (lf 7231970441589584003104) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 128104984289447) (lf 1144050654123114616) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 1026938370301657174) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 7231970428395444469768) (lf 68726792478821) (lf 68726792478821)) (node (lf 3522863) (lf 9445804912619148918820) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 127556503011396) (lf 1335431)) (node (lf 130304812916909) (lf 11544018974) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 738665109102297096) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 8560289124092278980616) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 3539321) (lf 8560289157077627813956) (lf 14161240211)) (node (lf 1515671) (lf 136354475212896) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 87965628260384) (lf 8255168603) (lf 8255168603)) (node (lf 8389566549) (lf 1062957271447273486) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 8412670146501176623132) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321425) (lf 135802839941188) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719037) (lf 936833390257684506) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905692598437) (lf 105562445316160) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 138550008840304) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394278) (lf 6493947543058389352456) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171569856) (lf 9445669802431304302624) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 129757271130206) (lf 11074084997)) (node (lf 131404458762415) (lf 136350717116456) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756686) (lf 999897532694511624) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1062934181702746126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 13087506460) (lf 1062971565098647622) (lf 2080579607)) (node (lf 4362543145) (lf 702645112269930520) (lf 4362543145) (lf 4362543145)) (node (lf 15101239501) (lf 1112496871106445348) (lf 15101239501) (lf 15101239501)) (node (lf 1040503) (lf 1071978764487606286) (lf 1040503) (lf 1040503))) (node (node (lf 999887088878043286) (lf 94569275416616) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1564735) (lf 1144000075715706908) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 1153057307447263300) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985919) (lf 8781695098869074690074) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6912598055) (lf 116561319690324) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 1026926275673751616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608659657) (lf 8781370829800298774536) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260685) (lf 130852890460196) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188963496369373188) (lf 3514795) (lf 936845484885590064) (lf 1188963496369373188)) (node (lf 106114751783085) (lf 139649654702126) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 12013060110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153425) (lf 882795691481792526) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10805780631) (lf 1638595) (lf 8781695136252470034526) (lf 10805780631)) (node (lf 11585104751533025091634) (lf 9150548914451132366872) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701911) (lf 573491) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 738675005982015514) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756967207516225560) (lf 107215270019136) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 963862686750916648) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304034852) (lf 1112516665268830288) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023808625) (lf 122056528871456) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 57727649128485) (lf 1117018065000661092) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839309448) (lf 1117018065336205412) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742819) (lf 122054918258696) (lf 7315742819) (lf 7315742819)) (node (lf 3359011) (lf 936838887815823396) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1269899) (lf 3285391) (lf 8560172059089269456956) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 139650862661696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 12013748250) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 17180917774) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 17046790270) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 837764099160358940) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 882803945067020336) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16846119099) (lf 8191147086930162090010) (lf 16846119099) (lf 16846119099))) (node (node (lf 11208532131) (lf 1135014320159031342) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 1135012670757371968) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705543946405) (lf 1071984262649856104) (lf 134705543946405) (lf 134705543946405)) (node (lf 116061638510497148659695712) (lf 8781496943784004911136) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 128104984289445) (lf 13423018008) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925315) (lf 9372063005305799114848) (lf 1925315) (lf 1925315)) (node (lf 1639378441600868458) (lf 7674728314962298044424) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326257) (lf 114361021104176) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 107764756545596) (lf 155655)) (node (lf 128105521225897) (lf 92369446043676) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027432133) (lf 1144039658134306916) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590605) (lf 9445615746041636225032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215997190170861574) (lf 3457393) (lf 936856480001867844) (lf 1215997190170861574)) (node (lf 12685058213) (lf 1638512) (lf 12685058213) (lf 12685058213)) (node (lf 5839167513) (lf 1112503467505221658) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 1044931877552914446) (lf 2056371) (lf 2056371))) (node (node (lf 4093878299) (lf 1008889888743620632) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 8412553052910864777244) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 999897535378866224) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 846761397039104026) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 55528894308389) (lf 1135014320561684532) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 136352865026168) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 9126920200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002337) (lf 8707745996286051516448) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3195205) (lf 14898937926) (lf 1335443)) (node (lf 129754989961380) (lf 10604118046) (lf 129754989961380) (lf 129754989961380)) (node (lf 7449731087) (lf 806241099449761800) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 8781695088973470040072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295474329) (lf 3539325) (lf 8781695121958818873412) (lf 14295474329)) (node (lf 1564839) (lf 136354743648356) (lf 1564839) (lf 1564839)) (node (lf 2056411) (lf 1044923081459916832) (lf 2056411) (lf 2056411)) (node (lf 16980582645) (lf 127550328717326) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 1116978478823964700) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472861) (lf 9371909845535072895004) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490593) (lf 999906875724562483) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664527037) (lf 1153006175592693786) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436549) (lf 1144019867797536832) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 1135002771931398190) (lf 581699) (lf 581699)) (node (lf 62129454243941) (lf 8191047997842755108872) (lf 62129454243941) (lf 62129454243941)) (node (lf 3252619) (lf 9445777888822361391136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3244369) (lf 140753058660456) (lf 1105927)) (node (lf 1071961176731410598) (lf 1638572) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1008921229322191048) (lf 1112518859460280328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 792721498568917006) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 1409163) (lf 1153049056546455622) (lf 14429659287)) (node (lf 12953526453) (lf 8265006119719660945432) (lf 12953526453) (lf 12953526453)) (node (lf 16980287645) (lf 936838890433151012) (lf 16980287645) (lf 16980287645)) (node (lf 2023655) (lf 1071986461069115406) (lf 2023655) (lf 2023655))) (node (node (lf 18144022470681) (lf 1008913530189774888) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 963880282023968798) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 135804584968262) (lf 59930162520133) (lf 59930162520133)) (node (lf 140203773386943) (lf 6936714450018637217824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 12027664488512300269574) (lf 116561655234644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 738665110377365512) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 8191291214212866113584) (lf 110511187370119)) (node (lf 105564995961000) (lf 138550545711156) (lf 105564995961000) (lf 105564995961000)) (node (lf 1745107) (lf 122057803939854) (lf 1745107) (lf 1745107)) (node (lf 111225898279995991730552880) (lf 1071946878649925646) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12416393353) (lf 15033983072) (lf 8781713156148537688168) (lf 12416393353)) (node (lf 138001394393243) (lf 7895918118056491204636) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 16577708126) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 107762474844186) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677893785) (lf 125357413204068) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862583857) (lf 9150620980841263448104) (lf 70922862583857) (lf 70922862583857)) (node (lf 130307497681061) (lf 1153057308252569680) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 7231916398394055458848) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 89464347826474012186542088) (lf 1135033563021803622) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1486246157188972610) (lf 8265105231896812109908) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 7231916385199915925512) (lf 15906726115) (lf 15906726115)) (node (lf 3408169) (lf 8707800041680603316260) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 127555966140476) (lf 1106053)) (node (lf 8560118009301034123428) (lf 116558702215196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 1144050653250650224) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 1062924286098456584) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105864873598982) (lf 3473779) (lf 1071964470836248644) (lf 9961593105864873598982)) (node (lf 9002857885867424759972) (lf 14227996756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 10737836064) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 103358791122958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861595) (lf 1116999920173121560) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 8265006121918684200988) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 1044931878560006192) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249050875) (lf 882790194058133530) (lf 17249050875) (lf 17249050875))) (node (node (lf 99517145063587) (lf 1116999922454822970) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728417) (lf 1026938374328189014) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273252903) (lf 999873890375286792) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358772929) (lf 999887084515278880) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 73733) (lf 3162439) (lf 17180917830) (lf 73733)) (node (lf 34637904994319) (lf 11544100904) (lf 34637904994319) (lf 34637904994319)) (node (lf 130856783577295) (lf 98415418064904) (lf 130856783577295) (lf 130856783577295)) (node (lf 140203773452463) (lf 792718200033984526) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474309) (lf 3441023) (lf 9445804930211334963268) (lf 14295474309)) (node (lf 2023591) (lf 16912449648) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 1153057305031344160) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 999913472794427406) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 864777999202385950) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 9150611967044938924060) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345375905) (lf 1044942872669356083) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 8781587012478017601562) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 126457260564582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 109963645943866) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 87970057289736) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178761) (lf 103365099356196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 882802288686039088) (lf 2617368583)) (node (lf 62125695688745) (lf 1409136) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159329734856) (lf 98417296834574) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856716849) (lf 999887084514967566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 12080734260) (lf 8707863116264642429008) (lf 14429708439)) (node (lf 12953526441) (lf 109961364242456) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266031079580) (lf 1112518861339328548) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 8121032761) (lf 7231844337501482516506) (lf 8121032761) (lf 8121032761))) (node (node (lf 53328528793625) (lf 1116999921246863400) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 9150422822457658785832) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 135805256138822) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881518900173848766) (lf 8781388857392947822624) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515783) (lf 1117015862219309152) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 1117010368754810966) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 8781388844198808289288) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162395) (lf 8191201135623248773156) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3539303) (lf 8560289146082511536176) (lf 110512261243017)) (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 2007253) (lf 129754385448974) (lf 2007253) (lf 2007253)) (node (lf 1007715) (lf 13153894414) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 15436636262) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 900812294920142876) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424395685918) (lf 16577790056) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599019) (lf 127553684439066) (lf 16980599019) (lf 16980599019))) (node (node (lf 864779649745649816) (lf 136352529481848) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 1135006073687605300) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307766132901) (lf 1112518865231642718) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525345) (lf 8560081971703559094304) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 92919941079177) (lf 138551552344176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925325) (lf 1117009263874408532) (lf 1925325) (lf 1925325)) (node (lf 1126030764565946594) (lf 8560081958509419560968) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3440943) (lf 8781650068370359042084) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 13153910852) (lf 1597573)) (node (lf 8560118009301034107016) (lf 10469900316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6376005711) (lf 135798812950536) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413527748780) (lf 8707800026287440527368) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1728659) (lf 3424633) (lf 8707800059272789360708) (lf 1728659)) (node (lf 1515699) (lf 136353804124246) (lf 1515699) (lf 1515699)) (node (lf 1549304248285167640) (lf 882803943993278496) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8121131093) (lf 936856480001851406) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319069) (lf 109964250284060) (lf 1319069) (lf 1319069)) (node (lf 139100906021045) (lf 1117002669220626460) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 882808893070671932) (lf 6510223393) (lf 6510223393)) (node (lf 16980598973) (lf 8707745992987516633114) (lf 16980598973) (lf 16980598973))) (node (node (lf 125906229436579) (lf 963877535526600768) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 1144037462198173792) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 1152996279987585032) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956119745) (lf 8191291205416773091360) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 565253) (lf 3293511) (lf 130855843250256) (lf 565253)) (node (lf 11142328850567662002214) (lf 125355600674856) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 936823497270362120) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696787118) (lf 936833390257324046) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 954862087250788484) (lf 10201686040) (lf 1071971067906097222) (lf 954862087250788484)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 16980386011) (lf 882795691481915428) (lf 16980386011) (lf 16980386011)) (node (lf 16443547829) (lf 1153035862406725646) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 1134993976845107230) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 9150620974244193681436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 1112518863486812228) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711701987074490430) (lf 8781650062872800903194) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2751782947) (lf 138551888470140) (lf 2751782947) (lf 2751782947)) (node (lf 125908377215173) (lf 1144024269400817728) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 8191075019440519381000) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178765) (lf 122056797306916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3277151) (lf 8707746005082144538672) (lf 11208302727)) (node (lf 1369155863667154990) (lf 105564793733166) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14698586323) (lf 103366105989134) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186193) (lf 1153009474127265806) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677910025) (lf 12886040640) (lf 9445777915210640457808) (lf 1677910025)) (node (lf 16711622825) (lf 9150539907251877609496) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034775) (lf 12617932860) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153058410315284712) (lf 90170288537626) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625612834976808796184) (lf 107214062059566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 1035937876733116456) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 999913472794427443) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841393) (lf 107762877497376) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 26940786663433) (lf 1144037463741677664) (lf 26940786663433) (lf 26940786663433)) (node (lf 127557309112516) (lf 1117015866312949856) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117020815994978472) (lf 107761266884616) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211553) (lf 8707745998485074772004) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7379454317793297612932) (lf 3309933) (lf 8781695110963702595632) (lf 7379454317793297612932)) (node (lf 1466531) (lf 12885819456) (lf 1466531) (lf 1466531)) (node (lf 6376054855) (lf 135805658841102) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 15570108430) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 16644595832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 9150341751067296202780) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 16577839214) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 7231916395095520575514) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008911880453079192) (lf 1035935128356700206) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288241696) (lf 963875884916981824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079493) (lf 1062977067421630568) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926621089857) (lf 846764695573987360) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 128104447402121) (lf 1144050657881211000) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925327) (lf 1117010363386036310) (lf 1925327) (lf 1925327)) (node (lf 68727060930661) (lf 846751501434454024) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178801) (lf 103365904662576) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 129755526299716) (lf 1597575)) (node (lf 130304812884133) (lf 105563719991326) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 806234502379896840) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8707863076682223829000) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147957907) (lf 3187075) (lf 8707863109667572662340) (lf 12147957907)) (node (lf 2023609) (lf 138553498501216) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 87968916750368) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 1071964470836232206) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 1008892087766876188) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 9150539909450900865052) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821471) (lf 936856480001851443) (lf 17248821471) (lf 17248821471)) (node (lf 17249050861) (lf 999883785980395546) (lf 17249050861) (lf 17249050861))) (node (node (lf 125906229469349) (lf 107215269527616) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595480224) (lf 139649520484464) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108013067185963174) (lf 6936669400828223897608) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1157564759124213952) (lf 8560289137286418513952) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 130856782774366) (lf 13221568645)) (node (lf 104465417232550) (lf 11678351406) (lf 104465417232550) (lf 104465417232550)) (node (lf 184725470445649) (lf 999873892053663752) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202605) (lf 1071941381091704846) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 10604339230) (lf 1071978764487606342) (lf 5838675991)) (node (lf 8120705081) (lf 864785696656195608) (lf 8120705081) (lf 8120705081)) (node (lf 16980386005) (lf 98417297113124) (lf 16980386005) (lf 16980386005)) (node (lf 974951) (lf 1153043558988234766) (lf 974951) (lf 974951))) (node (node (lf 999903581619609754) (lf 107213927809064) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592315) (lf 9298275991627431346204) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 114354578571315) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 8781713113267584204826) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 1116998268758130752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 9445453616455050592264) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293453) (lf 140748495257636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972292462395396) (lf 3375461) (lf 999895880608301104) (lf 1188972292462395396)) (node (lf 106114751783081) (lf 102266661453876) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 16576462862) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 90164651393038) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893321) (lf 14228676692) (lf 9445777922907221852254) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 9150593950447406153752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1466438) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 7674584209669826576410) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625756967207516209176) (lf 13423181963) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 8486529186987256873000) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132963) (lf 1112518864292118608) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 127554087092256) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727112224777) (lf 1135032463510175844) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112456) (lf 126457259884646) (lf 127557309112456) (lf 127557309112456)) (node (lf 8255283307) (lf 127552476479496) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 1062939679261245476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 17985404932) (lf 3309935) (lf 8781532987974186729532) (lf 17985404932)) (node (lf 11363716799950966136882) (lf 14362935382) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135254360342678) (lf 16577151002) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023651) (lf 882802288551657486) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 17047249022) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 864785696924631068) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 1112496871911751728) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9372081034554964132026) (lf 8560081968405024210970) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15235063971) (lf 1144021519413788718) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 116561655726164) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074085041039229124) (lf 1112519965414375528) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 116061638510497148122693696) (lf 882793492593016864) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 101716168319113) (lf 10201464856) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 9372081019704308629600) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 8191237149027105013768) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375413) (lf 122057602613296) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 12617039932) (lf 286727)) (node (lf 128104984289417) (lf 11544002588) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712333) (lf 1117019159479058534) (lf 1712333) (lf 1712333)) (node (lf 139104127590573) (lf 936823494653034504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014782356905990) (lf 3482023) (lf 999906875724578884) (lf 1216014782356905990)) (node (lf 134702859460773) (lf 16644636792) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 999897533902471194) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 1062946276330831886) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 1008913529116033048) (lf 4093911069) (lf 4093911069)) (node (lf 11658630518499585720348) (lf 9297996768450533867548) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510338129) (lf 1112511165563125808) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 8560136011600552755226) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773132748219717271556) (lf 1144021519816441908) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115557171361) (lf 1026937274816561236) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041038983332) (lf 792708304429236232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002305) (lf 8781532972581023940640) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597587) (lf 3227973) (lf 15570108486) (lf 1597587)) (node (lf 1062952877965025444) (lf 136350046027806) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966989007) (lf 1112485874110955528) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 8781713103371979554824) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12147957893) (lf 3359103) (lf 9445777908613570691140) (lf 12147957893)) (node (lf 1564823) (lf 15435956326) (lf 1564823) (lf 1564823)) (node (lf 1794203) (lf 1044923082466983968) (lf 1794203) (lf 1794203)) (node (lf 16712114405) (lf 129749620408334) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1116999920441557020) (lf 52228882915343) (lf 52228882915343)) (node (lf 103915996946589) (lf 1008892085954936860) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821457) (lf 999906881429028932) (lf 17248821457) (lf 17248821457)) (node (lf 16980549821) (lf 8191291202118238208026) (lf 16980549821) (lf 16980549821))) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 837768494254080052) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 8707556831907562078216) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326211) (lf 9445795903220870905888) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 130857722298476) (lf 1006706695)) (node (lf 130854635823270) (lf 14362706006) (lf 130854635823270) (lf 130854635823270)) (node (lf 114912791199944) (lf 1153019920025387016) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856913457) (lf 882793492458504206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 1597612) (lf 1071986461069115462) (lf 10671546515)) (node (lf 12416622761) (lf 963880281621315608) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266031145164) (lf 1112503468176310308) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 2023639) (lf 1153051255569743886) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 1026927928699289640) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 109961766895646) (lf 4228243487) (lf 4228243487)) (node (lf 64328745951333) (lf 127550328717363) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099734106334) (lf 7674584212968361459744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 1008923977697722454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 7674584199774221926408) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260687) (lf 8707655926492527198244) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261111943) (lf 3408231) (lf 8560226095687728234544) (lf 110512261111943)) (node (lf 105564995944616) (lf 105565599039546) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295916741) (lf 135804584968206) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279994892218925104) (lf 1153011673150554126) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 101715631349897) (lf 15301959780) (lf 9445795942803289505896) (lf 101715631349897)) (node (lf 855787295844221082) (lf 8264852999531353325596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 15570108467) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833435) (lf 10335338522) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863938201) (lf 126456924831846) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222010401) (lf 1116985074618597416) (lf 35738222010401) (lf 35738222010401)) (node (lf 125909316706469) (lf 1044957166320730163) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590897) (lf 792721500045443104) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 89464347826477860678582280) (lf 1144040762276560998) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695949) (lf 963886876006727764) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 792708305905909768) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 8781587017975575740452) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 129754989428796) (lf 1138821)) (node (lf 8560081976655523119240) (lf 117658213859356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941709) (lf 1144052852273938544) (lf 1941709) (lf 1941709)) (node (lf 1067481769849749676) (lf 1071931485487415304) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 3252619) (lf 1153029265336877124) (lf 1204243)) (node (lf 466983) (lf 139652204838996) (lf 466983) (lf 466983)) (node (lf 6510256153) (lf 12013797408) (lf 6510256153) (lf 6510256153)) (node (lf 2007157) (lf 999902477677985806) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 878288799225069596) (lf 1286299) (lf 1286299)) (node (lf 106115557187741) (lf 864776897878818844) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 1112516663121346608) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768189) (lf 7674728324857902694426) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905424130211) (lf 1144021520219095098) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115288670369) (lf 117659287814230) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 1044909887320080392) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224751841) (lf 1044923081460072480) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 122059750096976) (lf 2483101701)) (node (lf 61026184060943) (lf 95668786282536) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 135798813409288) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 846761396367736846) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 810733705035399300) (lf 3473791) (lf 999913472794427462) (lf 810733705035399300)) (node (lf 2023575) (lf 17046683760) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 12013830180) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 1044949469739221006) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282395) (lf 1008893187278503966) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 9298185919634883772444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564843680) (lf 1044942877702815812) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023726687) (lf 9445669799132769419290) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8412526040113556504708) (lf 13422911600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459212463387459588) (lf 1135009369001164858) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500754985) (lf 6493974564656153624584) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3162463) (lf 7674728336952530599984) (lf 4764852231)) (node (lf 62126769446959) (lf 16644407416) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 417806) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 1044923081459761166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642887) (lf 13087703092) (lf 8781650092559614853200) (lf 14429642887)) (node (lf 12953526425) (lf 1117002668952191000) (lf 12953526425) (lf 12953526425)) (node (lf 1135026967093543068) (lf 1071955128611618852) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 113643749955258445950943288) (lf 7674566195271317061658) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53330676293663) (lf 1135014319756378152) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 864783494948585512) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 130853897093190) (lf 64328745918533) (lf 64328745918533)) (node (lf 9408965512754617893054) (lf 9445471644047699640352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 1135024767264325718) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425576) (lf 9445471630853560107016) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195163) (lf 882795691616272420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309476966532) (lf 3178861) (lf 8707863098672456384560) (lf 756688309476966532)) (node (lf 417811) (lf 13423345728) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 129750358917134) (lf 16443416773) (lf 16443416773)) (node (lf 111830139851395718072385586) (lf 573454) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859676187) (lf 1138800) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 8412471988117571960860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 15839158380) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 129752707727386) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008894837821505688) (lf 138551552737404) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 864793394579767354) (lf 70922862469153) (lf 70922862469153)) (node (lf 134705812644037) (lf 1071978769118249054) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889525313) (lf 8707655924293503942688) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 128104447402149) (lf 139651063988336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679499) (lf 9150593984532266614870) (lf 1679499) (lf 1679499)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 8781713118765142343716) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 114362363281476) (lf 1138823)) (node (lf 103915728511141) (lf 136349911810076) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 720650710592782344) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3449251) (lf 8781587035567761784900) (lf 10403111059)) (node (lf 1564857) (lf 139652339056726) (lf 1564857) (lf 1564857)) (node (lf 1549304248956256280) (lf 882793495881351200) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131061) (lf 999906875724562446) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894365) (lf 954848892238331932) (lf 12684894365) (lf 12684894365)) (node (lf 103916399599773) (lf 1135017067730141212) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838113) (lf 1112496872717058108) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719085) (lf 8781532969282489057306) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413531813) (lf 1008911878976176192) (lf 99517413531813) (lf 99517413531813)) (node (lf 7121298999747529801888) (lf 1117018063457157220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 6051225685288554807304) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124410592) (lf 8560226086891635212320) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 140751448047696) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 126455112319016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184725470322766) (lf 1112503466297262088) (lf 184725470322766) (lf 184725470322766)) (node (lf 1144045712428351662) (lf 999883785980035086) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954862087519223940) (lf 13087473688) (lf 1153035862406725702) (lf 954862087519223940)) (node (lf 3825639465) (lf 7084252369413516525592) (lf 3825639465) (lf 3825639465)) (node (lf 15101288605) (lf 882803944261713956) (lf 15101288605) (lf 15101288605)) (node (lf 16443416757) (lf 1044957166320730126) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 1144001176099864606) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298010295745849426076) (lf 1116978477548830748) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 1071964475467087940) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985967) (lf 9445732849527552720922) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3154452519) (lf 139651400097918) (lf 3154452519) (lf 3154452519)) (node (lf 125907571875973) (lf 1008911877164236864) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642281) (lf 8560009900915381501960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 91269532549255) (lf 3318163) (lf 8781532981377116962864) (lf 91269532549255)) (node (lf 1369155863667154984) (lf 13423198254) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14698602707) (lf 107764152565774) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186161) (lf 11006148622) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2214797321) (lf 13087801408) (lf 9445795929609149972560) (lf 2214797321)) (node (lf 16711622809) (lf 8265105198911463276568) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 13154803780) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445854497302812360888) (lf 6493992588950267789338) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756950164884652056) (lf 107214464712756) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 109962437984296) (lf 12819325087) (lf 12819325087)) (node (lf 107598382910851810972958756) (lf 999913474472263760) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841377) (lf 10737991712) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 31339370061861) (lf 1035953271707844708) (lf 31339370061861) (lf 31339370061861)) (node (lf 114362699776136) (lf 1035953272043389028) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 9127378952) (lf 1925227) (lf 1925227)) (node (lf 3277089) (lf 8781532974780047196196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 900812294652502150) (lf 3342701) (lf 8781713125362212110384) (lf 900812294652502150)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 140749501890574) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 15838576654) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 16912572540) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 9297915703657241051164) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 17181335680) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 792718201510559770) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453062808) (lf 107214061568046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268019740704) (lf 105564659908672) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079461) (lf 1112518865902731368) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926620958785) (lf 8560136014899087638560) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 101716705222821) (lf 1144052856904466556) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695883) (lf 1035951067114553440) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314408036) (lf 8191201120230085984264) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211569) (lf 107763951239216) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 130855037943876) (lf 1204363)) (node (lf 103365905588388) (lf 13423067166) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 738665113665699848) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 8781650052977196253192) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295441555) (lf 3219847) (lf 8781650085962545086532) (lf 14295441555)) (node (lf 1564851) (lf 139653010145376) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 135800424022048) (lf 8255135771) (lf 8255135771)) (node (lf 7852564565) (lf 1153029265336860686) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165851) (lf 1008913529384468508) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 9298113862040845713436) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 936856486645727300) (lf 15101321377) (lf 15101321377)) (node (lf 141304224653501) (lf 1044919782925189146) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905424130181) (lf 1116998270033264704) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933327044768) (lf 1144050656337707128) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365787996326) (lf 7231817306008113594376) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 1157564758855778496) (lf 8707863089876363362336) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1351813) (lf 3342667) (lf 140752387571806) (lf 1351813)) (node (lf 1071961176731410598) (lf 12081004596) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709085573321) (lf 1112511162878771208) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 1153006175592333326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838725143) (lf 13087522846) (lf 1153043558988234822) (lf 5838725143)) (node (lf 3825541145) (lf 954857689203769368) (lf 3825541145) (lf 3825541145)) (node (lf 15101239453) (lf 135800692457508) (lf 15101239453) (lf 15101239453)) (node (lf 974935) (lf 1062977062656868366) (lf 974935) (lf 974935))) (node (node (lf 999903581619609750) (lf 878297596123529256) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 9372080982320913285148) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 114361222430790) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887615) (lf 9445804907121590779930) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11745435815) (lf 1008923977362178134) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 1135012667536048192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 90169080578056) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 7231916400593078714404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972293469052934) (lf 3391845) (lf 1044931877553094704) (lf 1188972293469052934)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933445) (lf 114354578415630) (lf 5704933445) (lf 5704933445)) (node (lf 62129454063665) (lf 936838887815544846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520954929289) (lf 14362435670) (lf 8781713150650979549278) (lf 88520954929289)) (node (lf 11585104751532957909018) (lf 1026904285441196056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 2023494) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 8781388854094412939290) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 116559776407636) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 1026913081534218280) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425541) (lf 1071971072536854608) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808577) (lf 129753110380576) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727649128457) (lf 1144039662764933220) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249731208) (lf 1117019164847833190) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960547) (lf 129751499767816) (lf 7449960547) (lf 7449960547)) (node (lf 3227941) (lf 1071946878650204196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2195460) (lf 3342703) (lf 1044938474622861372) (lf 2195460)) (node (lf 11363716797751741530148) (lf 15034024032) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135254830145686) (lf 846775146571595802) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023603) (lf 96761721257998) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 711652313336627224) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 109962706780188) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 98418102419504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2072701) (lf 8707655920994969059354) (lf 2072701) (lf 2072701))) (node (node (lf 15235080355) (lf 1008913530995081268) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 117661167353942) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229092) (lf 1153057309863182440) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 116061638510494949099438144) (lf 7674728328156437577760) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 1035953266137808996) (lf 1794187) (lf 1794187)) (node (lf 1639378441600868452) (lf 8560172030501967134728) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391797) (lf 127555160834096) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc27c80cd02720d5c19d84d311c6235447d88d102a2054c35d86e9117222d439988b122f22332402c751126a2012499c8df11ee24cc482807b028604ec27891d1018224dc801878f11e6475c45a49378ea2468c49ac6c1223d24ce0608905028601ec061813911be23dc154813b1266147480149338ea246148d149058182241446a900311be0ffc1fb8933238e140c47d875f0d8e46a4479918511ed24ce49b89350ebe24cc36091852351241606083ff07ee241428e91c88183237c0a180c12312469447b518585ae447a4cbc3ef07ee1122482c4ff2391240603d8351019a04e247fc8ff132e469c48248ffa30a23fc480518582a64612060c0c111a9237e8e288e32356473446f88b4a39b475405291cca393050c03d813b2391237e0a1807b029a22f41a88139019a122446f51d5a38a1bfc8e9c3ff07de13328e6d1c50dfe0ffc1f784c6a35747140a188e311aa1dc406091ab02a6054445a91cd117147168e991c511a9474e1ff91d50286474c1cf83530552400c37f83ef23b203fc267846d0db223cc3a988faa3b347540a1839d023222e28e9d1d520060b4416791d3238e23cc45a875311f613bc8ebc48b11bd474e8e988bca3ab474c45e851d238d0b7613580ed05b9474e8e2814300f604ec27891d311be23541a88795027223cc061848b1169474e0a191c5237223528e8c07b239f0a6c14b8138a37301ec8dc51cd80f6030c09c833b0276134c47d88cd0d761b843998819239722a445351c5a38a1474801876f11dd47168e291c9917a471e03d91c71df6047474151c780f6047c0918e2ca38b050c03d918902761474801875911f5470e36082d50dad470624e812701e146fe153839ea37b05a41ce51bba35e01fa466c07b0186028c09c88cd06ae0d4446890ed11a9209644f8824a3730d441cf829b027146c61d18035236201f256dc5cb15b546de06691b588a611f28d9c3a300fe46c61d791af8f7e205c41551ad9062223c3e2481f903e208445240c1828601ec0118021001e005c1fb91ab027613dc1af81390182238c0a988b4a35722f40a788e2a35322f40a588b49003225c400480f9152203a47fc14f11fd469e0a58153125d469626191919172464445e51a391aa23cc3af88faa343070c2ce519f84ba09028cec55d0d19466e09e827ca2df1b0416a916ea3331b042e386d6a32f1b048b7519586a20e7a4f9c1bf0479267e1ae86329337267c4e489e90eee266a4cfc99f13e61dcc4cb49f38eea1ddc4e44805900a27ca8c1c0ab0991444e0f0829322261f8a4d2c571035920168c189a48f531ea4402427d84d209f28c9c6c30dd61d1a8c8c14711a9463e2db89aea31b22a4448518b91ee1dac46a47e7910e1f9a8c4c07b13a713d409d49a5934a1ddc4e95187903a225644b8894a30b053449651838eba1d7c4cb517780f609cc8bb51818dd61caa8bfc7e7110e226209ec7ff112504ee09d82a7027945f60ab917b8f6e227c3ea51798f52207a8bbc34d05cd21ae443886aa2eb1b04353917305321b5a444c6c10d560b2c36b47ab8f56222433751738a6a167240dc81b0fff228c3ff51718dee1d2a403c7ab100e0a4a432c8a910c945be35286d6910b221c442437190320dc24e6c6c306ba1d2c3a6868504720ac24cfc99f0ef227328b6c2730d861bdc346516b84e20a3216dc6e504d60b6a561c86511521f8a121c6eb0e91090612082a504852afe561848d157d45a625380f6a2cf04bc09680fb22cb09cc174867b0561458e13986f105d9458636086a715a9303613982e695af1b0460645878d822b5a2c0c6c5038e14f42cd43a18b0219d42c3439d87420a5c1ce515f8e3a1e842638c0d85aa1aa436d4c0b977a302c3ac8c0ca2bb045423584c8a2b71acc2be51598f1a0d4c3a542d385a6084a8abc0e9026a0ac28aac2cf02be03a28a9c39107020ac28a8c873104f223c413514f854a0e6236ec2d10db92b763608adb85aa1b724f9c9f3139a1d944cf47ef95b60a9c3a642378d760d2439a8237115e221c3f74adb8d8611ec3418746842b070c2cf420f841e0a6410a4ad585aa1b6a060c0c3018213ec1ff802a95a72b4c56a8adb09022b728a6c2d70db92b5e16b86da95a72b4456b848315a52b46243848d15a1452e0e585350b35452635386d4a28f00cc8a2c07f04a6450e3db889f0fed45061d187b510460ebc22e8083227f03fc267513d8746152401883b08f4b01fc3dc87a5104e0ec289dc5490bf144e6162839aa26f0e8c2a883b0a26b0e8c2a88037076144ce01781dd00b944c607080aea25f20a43f0c8570fc112a6254868ca25b178c307512b809e44a61178088a24f12b4201444d8066113403f5125806e448e0ec91218092017288fc6a50db1447601b81db0a9a062288dc01b002644661038072905b227441651178c8217e288ac2930ffa444e4548806a2230d3c123510f809e0222886c20100e5442e20491098852111a883c7b5220b22743e0510381be0ac23e6c89d0f9944063e7889f0f851f7e43a88570f7911360c487b9111e1f7a225c44b07ce113287fc6c503860ac287ec3590dee0baa87dc6c30c5a43e60e585a096cb43e460385b316c943e62d285a916cd43de2d28be0a1eb070c2cd50f38b4a14c42aa50f1818a11ea877c20503e60ac2876c2b505e60dca875c5310b2143a60c581990055) (ReplayFast.packedGroup 6 0x1f7242bc88710c1213e451888a909b228c450484b9146217a408c8a3102105e645481788fd322a43f4483d90ae22ca40ac857102920ee43d884c9073223c4254831911e20c2404c89d10111e8e44e87a2901b2274427466f911a19ba1f2c83d07c9202e41d83e4901320e41f24293901a0a4a3edc80b05251e9e404829282f31f6c0bc400b8f4e002a3d1c7a30015443e20f910ea34300f41de51858d8246128c4c3492311466636291a0a31b11648c642438d86090a8bac2d5233116e62dc9174a2e71b148b951598d8645628b4c07b22d14536360914ca2931b048a446dd8d821b7256ac6c115a9452e362914a842b1b1410a40f980f603e207ac07b01e903ee03d80fa81fb01ec07e47478d861d1a177c27305dd0bb613982ec8e9f1b0c3a747498d861d2207bc07b01ed116e1d4845a8db71b0436d46d78d821b5a36ac6c10da90eee1d383ba8e9b1b0c3a6459d8d8a167287cc6c521f1168636285a08b331b142cc50f58d8a43d22cdc6c50b35167e362859e8a830eac2a043c1874e0f021dfc3a7077d0ef61d383bc830309d40c050f18d8e43c223cc6c708f111ee363847a88ff1b1c23f52a5874e4a928b0c5c722c14ab624c92ab88ba132242ac87b10a94aa615880e3050602ba953c8250f5d4a96021840b08d215ec1e0526d894a49b2951c6cb15554a8637586ad0abe1a3294fc3e707e6132243ec85710f94a762af856f0d194a6e2059299874e0f741de51a3874e468a94bc52b072a4a5608a80e102ed4a160709284a5270e3c9445291807e06aa05ec04f074a1ebc3e1882f00b601740438089078a02f41a381b725051e9601a85510f494a3e3d787c300b6021c946c0d3023605ba944c0532511468e1ee91a2a5170dfc11d8264a51301541585287822a038455c5285a4fe02c2941d1cd00b60afc88952818856128428f84faa4ff00640374ac39586078293ed1510bf149ee242805aa4f304545055275806a49d293bc3a723451ece40b87b2a4eb01f43dfc7bf102e212421b4079840e01de03b800d00f149ce356872aa3ef101c8fb5271809247320d8c049248106a60d88013035149be16780aea4db128c346526b806a1e9290ed21d08361074867526984120ac2767c107020a3b3a3e7c89f0f9d499e2ea85d30a6a1682368c6d10f414996232868ca4c7088c0d85261874e10141dd525f83be017a92ec7af0f6f227c3db525b8a46112292cc19b041d495e1b79012a4ab0ea42015253874e010c1de5233805a48ca87ec27321f9494625084c8a49f1bd43a5524d805a077c03f914304ad47f620391fca497450c12a5249807201ba923d20b099949161b4922085d709cc1ab82eaa4871edc44f87af2483035c02d4955927a256c1258954a47f29ec539875d14ed48f613982eaa4771a3491283ab080548e628d8407089121a644b88688ff7205c3fd52378506069a91ac5250e7a1e72919c1df2241222e445866ea463006c0d5485b8036069a3e8c85b0fa148be1d383d1234548b601a85490f4947760ef80d700bd1ec601a91dd00fd018644787b100bf0184000805ea4530e9c914522b88d6131a8aac0c322a948a602083c0a36f1b1c8db447d89f21b1c066847ca44f06fc11f42e984e60ba2499c4a112651f6640b87d8a36b1b1c8da52258bd617a4346522386d20562910c2231485487e14182b0a43b486c85a8421215d486e20b84152179486625091e7230213fa90bc1150991485620385290889484e06980b0a39314948e452118e8a13fa907c03b01ce07f403c520d8a3e4576205915ca4171bc4174520987561a32903c51b08910b9e23682e6a40b0b3c1cb520388d602c2900c52d089147fe0708070a3fb14a422451fb849247e61118a4ca3ef149c22451f5874e0f3c8d151f38a421122409c87b102547c640b87bea3df038405847d790f61f5a8f6c6c708f947ae28a843ca3d3128427f51e78e7a128428e84fea3cb146421e51e380f6024c8b451e18a2610f28efc107010147763df8817109210f28edc02d00fd47661f091c4a3af1b1c3618502a3ab0fac1f391d38d8e1b0c27c51d1822e05da8e6c02d00b9472639e84fe8e3700f403a470f8e1e1c6c34651c783b6451a8e2d1a700fd46e61c18393056146ae1f483ef235309dc13a802aa34f1f7c2fd51a5805a077c8a247f990ae1fe28d1c041081611ac1dd4875837243aa280c85710e913f628083f309f94636064847aa2e31b0c1ac91708e971b0c3a5518b86320b9e378872a851b09cc189828d05ce00fc0c880930055462637086bb0eaa1874398511f80b61f063e0889d0f592b6e14d8297028124de8c588f29267147c2664905808e240603f87b7113e1ebc02d483f907e0f9247dc825108523de01a88df80fe10d4468c7bf102e2122466c2cb015d1b6636086d8916b1b0456d48b180fe1ee402e88a7911e1ec2060c8df11ee22c40608143064a229c1ce48b1916203040a188d1116a229e46680c102861e1c45391c891a3474c466c8df11ee22c406081430f2622d68dc88bc9163030446f8143001e007c8e388b11172052447b88e30a3a12f41ce831f016d22c68e380c111be22c40a188a711ee0c943c3839c9163237c26188f6914f0ffc1fb84ff120213e2060c8df018223da438d18d114d20163e18153913e21c2060c0c1028624148e88933100a050c03d83ff0276)) (q (ReplayFast.packedGroup 6 0x507e42091052571507608e8086a8374b342ec83e4a8331ecc42454178e3a131a94dc5792535501e20c9406a823104c016940d26d25042a0ac8311089504e468807ca82301243d7882f078e16b4938540f805a1f7e2fc87df00fd5036016940b91465026468807ea80f104c7465405828e0952a01c2530116500688287f4a7ff44149f353fd803201d29fdc4ad027d4fe62f18634a7c31ad49f053f783fa07b487493f581220ac29f9c00700b944be8978188a7e3074413153ef803202d29f6c46f08ce4fae9b3860ea7d300dc2a883b2a7cf013c20f808687cb20c41f2521380620ebc02d845d242549962369264a7cb0aac09f53e38f964e9a9f0c1a322d54f4e06b93d2a70b0f449c253df845e022a9eec0fb273603da894c42522514f6e15c86ce8def133426486af0dda1a321acc6f706b21d229ecc35701f54f5e4268706a7ab12041e253d3808e4eb29e8c57303594f3e23a8bcaa5eb117497a53cd807211ac95f80b1016e1ad4072916aa797033423f51178bb2445a934c1f524d14f26080849d023e13a442888530f9e20c4078800507894f1e22d868ca78b11949b34157890a055a22cc45923d94f0e087809301f54f060d8804925d3106c23a92e8a77f100c07d86f905d14ef625084c6a7771ebc3db92c088ef11dc22d53b98942100a9dbc573257d4ed60ca802aa767047c24e80f0a72f10349cb52cd883a4b32561c1b9158621d2921c04724854ec60729288a75f006c0d653ad8246142c9d393ab82ae1f5c3e353a98f5a44149d35283821e4a0a9d3c4230246021a9d2c35705d14e8e027841f023a04049d0d313010d4e7e207872308da133a9cec5e3224f01ec893539b86ae21829ccd34d0d194e5e2bc932ca72b07748905393859203a29c8c0d725914e3e01a854926db4db403e538d8e3a24d29a7c6ab269d4e2e2539389a2d203ec9c3c4cd025e21829c2c40d0ad646829c1d36b221d4bde01d92f6a70311d49ba4bc98b162f229bfc2cd04194df6211812701154dee03d8093015e4de60c6802a8d6f02bc35b80b0a6ef14ac2665375883a162c1e15373806a4dc62a6936f80fe4db68d783b0a6d71f0c9b4c7b700fd4d9e2f385e50d194d9605780b126c71adc8b5536181c24b1a9afc71d0c214d761e382290b1218ca9adc47507894d66936868d0bce100a9abc2a704854cfe2f1856d267d4d562b592bea6a7202c4285301883a4c029a8c42325614d1e2069346a64b108c992534f85961b629a6c09508b54d2e1078a32a69300940d553478af2494a9a2c1d926874cac9385341878e46b488740b9805a07648ed87bd0f721f844538827239a017c1d7800701a611740c38279016702e400880b2a67f4acc999533d83b24cee8ed925d23991136003844ca54f00b40ee9303254e473299cc7110d194cde20685630aea0ed493684cf0c02100a257c4af0d194cd6433884b0aa94cce207860b24ab1c8c388926d24aa1a32998c21903f600fc0d5802501614cbe1aa8860a4674cac919532d8bc608643075125a24a4cae92e91daa6531f0c993c7b723b54c960938086a64715e495f53218f6e020a98fd1e700dd4c76207931b8e3a182a98cc7c30f6e02021e4c48507914c5e021857907814c562c483c6a627441c041531186b21bdc3a7519d8ad24672337c55510ae19ba987c3e707ea183a986c86b05254c2e229847aa5c71094971510381ce440a984c82b23e201f2983c7b500f94c062a69300a60b20b441153038a9a0ec2980c3b10b16208c41683c6a5ff15b430752fd89d24bee42a8832a5f320b43d652f7840201ba97ac827075d1bee39e84f885d71bec17552f3818e032c01552f1a20a021a977c45d075d4bb600c8070a24f10ac89352eb8d6615fa974c7ad105a0f12973d28900dd4b964048823075d4b8e0239128a56705f495952e1872a05b296fc39502e94b764278866a5b7081c13243cb8b1211c41e552d988ce1a3296bc39504c94b560849282a5a7159c2bd868c912f12b444b52d18e7e4b3e06f91e6a55300fc95452cd8b160f1a965c87d10694b1e01d92c6a593011c02d52c783f201ba962c09301ed4b0e037929386fe4a4a960c02d00f949260709248a57f102c020846b07814af601a83aea57711d48e452b9808e021a95bc0db01c60ac295ac5970b9d4ace2b085950a814ac60238088a55f207c3845283812602c2923c4a3094a159c346522d8b2e073a90ec07f0002022290dc6f706b20ba290cc22f221d484609391c1241700140435201804a02ba8f9c5d9045e189a8f3c1f104060ac28e4c04f0789459e02387b5220a02228afc40b2341455e433884d0e1143de0169282a1db09cc92350eb881e457a568c07b22cd22ce21592189153030c8ab48a3882610da450c3a324591e961d187a4913f10a4900489d885647ca44bc42b2391223e215921090eb1af443a47ef8d861fba446c49315a1222e35e90ea8b271af42c945918d7a16421d7c3a3075d0ece1d183b287630e8c1d842df84d60b7a367c6b90d9d1cce35d87328e6b1aec39a47318d761cc21e5c3a507950f0e1d283c287930e941e443c7874a0f1a443c5a721ed09ee134827a84ff09a413f43c5874a0f1243dc33d21d92186139920a90bf4874410c4132435205e21591e68fe720843f947db912e1f6a005c81700151f2e40b87ca9017227c40547dd913e) (q (ReplayFast.packedGroup 6 0x558e3c18934a287095c8a18080aac31aa42c3555f8e8204d427f555d809e556e8d692ccaab32a1caabd14d15ba01da42cc7cb10b155562848a90aaa722d48a6806eaaa30c841ce554f84a60aec12a554d80fe1edc42194eeaa971c9c34655498942109c28d84fea9ab108ca6a5401a802094a876d0ed01f554e60249538aa8f148c2225539aa72228aa9fd53f0111551602792ccaa870d5c158412180960484043543ba876016aaa0c0e100ed48c60069230aa7f1f2443e8626a72b00bc9ca553d8a6a1662a9dc419008e10dca9cd41900b94486024912125f24b32a9bc38923a154d6097816c825b025c09680f6aa670a140d3553183da05ec0d3552f8122037405a552d83f2099aa95c5770aca1a32a94c417082a427aa26c3eb2899549e01e83beaa4b06e42988592aa47197c21e51c9883e4722a90c51501ae50f2a8fc409088d494e20292528cdf105c21b45e18bb21784337551d8bc6103ca2f924f0805546ea5a94c0a6bb013c882882d26ba0222a8cc1ab035205f4143868ca7c74aec02793e3106d545e0838082a92f00c41d752dd8a2610d22eec5310a92177496e888aa39320b4882804f2392021c2389496aa2b011c953551380920f1aa88c1d900b9543e28d8444aa030dbca80550d875e4aae07f92aaaa17033423d55098ada183238fc71f0c19505e250851d282d541e3e687b48877144c21d5505820a1f32a81c41d0789540628b815ca9ff513c13f54fd8cc21ec2a7dc04708324ae43e094caa9f30404a3c54f7859e0e6aa7ac0c523d953ce153829701d1283e50b8a0d0906283aa1ec047083250f402d54f1801a4ebaa77c4170c9a10da480c047005a2402a76ca17091a2842a75c40b078153a61e39415086d4e9607d93a501ed539e20994e58a2a10d2a71c03f016a538601281aca9bf143c21a53ef80724fbc03754dd881600f41e054db883e4722a6cc50529af106421a406180c21ee2a6ac1272571534e0e8805ea9a3046405954b189ea2dae1af874c95fb298c53a82f314d52bee02183c095f32bec5b58af905e62bf25b5cafb05ea0be45b54b81a9622d642d58b5496f70864a304b71808e50ec02e4b6f97062e042d88b8496d31054283843495f72bec5b482ff16dd1b4638c86d096db53445bd8b6d05e62dc2a68d4d116de0bec5b554d185ee0c045b454cf81860502a66c11508d6010405b54cb8062016aa64c03500fd531e20c8088a23f011c88f8088946b28d42db8aa2a98b045ca61c7210995484642084368f9b1f348828423242153062a483b0a64315749364beba6fa2fac3e1800326414db601a936ca97f013ca314bd5819200aa5e3c5af150d2b3e2838475178d2b262ca8632948f29245238487149d021602380848e131b84a348709109a22aa563cac717aa2b242438ace97ab122c2448bd4958f2f1c563849317990236027841f011952f684881271d2952ee28394b9882a10eaa5bc419086d52d647d8436a7b71a5c9ed48a58f522292a59c89511052cce2d78b32a96316dc2d68bdea36700d48d954af87fa0fcca56c6c50d8618baa55c04700b952a60828080a94f00fc05751c1812202ba880c3f907fe0a8c02b91a897df0954a00910e97d74df45f4d10123812b4e569888d17cb2f94244848517d52f965f4848f17dd2236248888d09162f929fac03f016602c413893f4a94b4a2403a4b5396a652945ec85b517c152962d985b717b52d4e5ab8b590b622d4aa51c65f114552863da807ea93f10a4221549d8bb2105c404549b8cb210e2978c04725e21ed2a4cc6410bf5525e08d84faa417482c07854958f721edc4138843075e10d422e85050995134602783c68997132c1f584d08feb09543fb87f50f6e441403f80010109524e0808080a8ff1edc882947f00f9524606580c300e1523e39784eaa34f469c041548d821645a298fd103263d522e20d847527915226071838f02ed521e070803906fe0e241c793652512024498f548591a210e2a41c0e5050202baa40c7bd0f9201fca3fc001010d51f602483c4a8f723ec1d75479806a01f2a3bc74d0e8e0a5ca3ac6730db118562e58ad48c1b18341f68614a8e71bac277915881f312b407c547189de456434190f0838b00ac8d481c505611bb637686ef080551be1d3840b08052b5e8b08ad7077d51b63cf879d0d4a2b523efc0330a961f7a935c3a324d551ae0b4831d073551a63708730a8cf1d641a18374a8cb10148d05463883210dca108088a8c3178c30854518dd61d2a89bc7b90f6e209c89b94510761517e250842b08054a6e021929aa8bb00cc03f545b882e191421b541b874a506aa2cd2cd0c8a505445147e590221f92a2bc35f0e9d515622d9366a8a7132426884990dfe202443785faa8a301243d7882f00b601741e382bf1585513e3f38802a7b34f64962484b83c2212c2aa544d87fa183aa25c10b094e1322a24d0f31097212c3f2544787fa1322a22c6cf230e0dcaa21c51d0df55106a108434a857104c016942aa87f14540d8943da83210d237dc42b0df550ee97887aca873042409892c4a66315b499854378d82173aa1ac1fb2867086413354318ad644b2a17c71d0a561334a16c3fd0c1550ae03f94258f6e50944218434a853179c2f2942788d24b62a12c0490f6a1ee441688a700b612241e25423872a099aa0fc419283e10d2a10c7cb1091) (ReplayFast.packedGroup 6 0x6b256fcadf1806122c5f956a790525a9628085fead471cf428e879ead4300dc2a8927cad3f09c413a81acad3b104c20a905cad3709dc13880b4ad330f54542569784e209d433c86890afa06b2b4ac03901ba0244058428181ca0a04a68569383fa07b41585691821a03eab47c47509d15a3614194a6ad170a141115689905a4b32b43c0dd01220342b42c11f2cf55a0e08c84c8ad03176493e567f8ca218fc83a50e58c9a197c8725237807607f491b567d850a5342b3dc10324450cc61428330812f030c04b9168acf30dbc2888158a93b52744205677894e133a274c11f093a13a2b3ac093021a529aad7c4ad2b5d1bde37b8402ace70d441cb567186de095ab37c10702b14f0e25393c2a76b0db40ac41a5834a4ed29a4c01126912a865508aa30b562a92b36c3d911b559ae1c48338acd30fac1fe86108877105c324843aa35f020c8d783aeaccf0e3c1028266accb086cb115663806a5986a048436ac93103c39496492c3d597e1ea8072a6b3103c9ac565d881e182c1fe84c6ac4b0f9cb12565b883a51f2b2cd61929bd595e24e8808a9a7034ca6956558f72229c3da882d083649c42d49512aca70124966565184e209cc19b564f84ee09cc07d4cdb818e030ca534c4f99b6313a3f6c54326650c1e04187ed060d59360fe806eac97024c086803f050a02da257c4b1095d59261fe84ccac8f150c93554b98a1e52e247dc3af11f610f224bc6cb092d5916a42807cac8701fc20b87beac83005401481a6ac7f0f9c1fa8612ac7b1ad48b5563b8ce61a042c156398d8e033415854378d8a50dab1bc40f0e52045c4994c098b16190c3978c08ac6b1ab42c1563387a6547ab18c0352c32228a897c037225d56a620e95a8a6f700fc9bd53c988364f2219ad193066951161289444a43b106490e53e3883e4f8aa17c40f285d4c0601b9300a48300c492051f38c8247cab0bc2192c2d44661e99118827b0ae409e557da29255f2aafc5252abd56363b3958ca577107c95d5517805a545a446c0d31119520e01c9482a2030a84880546b858a51aab17c037260558b60179302a5ff086497f417984da05e2b15c3d3223517b629f85eca65f0d4499755958b4a5652a97c0392a5d562e15c958aaa6300eca9844d1883e1342a92c5a92a49531629594c4912f04c444b48758b5221d293ed27d0761562618f9588ac531e3c8c25627818a46d2959c5e925654636363918ca2eb1a9c8ba562587ea1842b11c7290c19588614281a899b700d41d1826f04da01fc3da87a3009e336ab0fc21b2ad12ad65598a7b0ed62ad2b0ed619086d55a62079568ac370e24133510d80764432b0cc8fb0761585e2078207007615b40d4932d035605ec0be860d0e3a16849a785ceac2b030c09f5613884e575ab08c4270a46575ab07c4a702161332b06c6ff099d582e1b78254ac130d3c12256079086581628a94d6ac071ca4af656018c821892affc3b111f6516aafec20100ed17b637c85ecabf72034275553588ba57e2967c03923fe038408492cf252654d2afcc03901c24b524cfc99f0c5d560601d9580abef0dfc0b955f58a6a16f487a55f3894257c628f84c8aa6700fca99551b8ca2546a955d2bd255651e2005c419074609bc1368047006210dc0058848a3c7043c8f152c3822a03849618176a8cb0f3ca3254cb8092532aaf7c4132a2557b62538111099d4b3eaf68071259e01caaf6c05500a6440c8f38076abd715349b6555b8a1611d420d84e8a3ff00e48ff512b809e107caad912aa28f08bc8a355e98db2579e33a86a70b421742af2c2d70db1578e01e83d12231578602793d4abbf087c89655dd80724a12aedc5f11011576693d83c4abaf1024224528f808e4a3aaeac05b068e06dc05d90f6aba7027401555d1896a100aae7c45d2365537e20a94deab9b011c9d355cba69e1752ae4c40324130ea490453a9808e4ea492055c78d521b52ae2c8130f59570e20b863f086d494e1e69252a7e308a49f852538ae6494aae0c6330c620d7c2f595bf89ea1d2a94cc041253150e62569438ab7b103491455bb8942147c21591c8ab731cb431755b780924d6aadac40d079a15ac1de55b380921ed4ad8c82d26b54c5e206931685d70774017953a81e703cc175512fa25e0ec2ad7c09301f956b62118086ab570f3493b55a9809e506aad3c45308f156962ec863b0bf1568e32888a2ab430f3cacfc405221156762a192beaa8f109caa3532f82be53da31bc319265d18c631b83f50c6104f6ac5813d27b5566e04980f4a6b7106c9ad43358e9a45c41a98334ab331a6437285f50e0d565e350827cab2b06ec30d888aab270b043675591819a0502ac7c285035d511615d85b70d2e1dd4a2246158d521852ac6c6910b6e1b3aac5c69704f5562616295878d6245aaac2c79105a224d2ac1c1172ae556060fc81aaaaff1a9436a481b86ba1d32399c6e10e650dd613d881b06e955f6010800f269e2b740d652f188324bc4960557b8d4e161aa9fc4252a7d55e601a807f235e4fa2abbc51f02e155d62a1845d076555ce39084cca407003c00f9202a77700b402393bb00b955c62a1936c85971aac165556f86a20e6a165c2cb0db555b616586ab22d5204e20f935c8fdb204c3dd47db8fb61fb411a556b87fe0fbc29484c8aad31ca43085567875253d2471c8e511c600aaab2c0cf2369)))) (q (q (ReplayFast.packedGroup 6 0xd6c0a05407822a4d941129666825f373c01c820701c201bc0298055003210c401a9719022a02c422e83af1056209c8f88845010604bc8049013280e5c262898655086504be0708115294e09c4082812f255238d471985130caa104c21952a981c20454a53828315a3129c56891e2825f045463c8e3f255204bc8f156af8c7a5aba747c1fb2e3200d4b8496f9075e208c41691fd084e3a34adb8e8eae1307ecb8c84310bde00d4b848823105620b48f8808301fe0414294840723fa572c1f9842708da133439586f1278638ccadb8e36ae1300d41d796f988ba572e29491fd022a4a7a6e7c4312b965c346e796f923b61e94b8491b29b9f00d403f841919e21ee447b87a5236619544538dcf091e4b22b86d5cb08625c3473856818c7a5a02b99c26307120892b86d72f0f4a399a89bc41f226d572eb8695cb01c600fc0fd8431006a46ec1d88543286e17442ea934f0db206b433c867502f64adc94585a0ab9707ec218803523760ec4a7185432b955cc626c91daae5f1954b96c5130f615c661c49718ae17209c422843aabab150c9b754cf8d821b0c3cf50f781c207e46bdc3d500ed35a610b962099e31064b304431872a533c21844d9884a011c3da87b9220a229c04380892e16016a218c43109b222841d68cf12061359e3d28e5e99e30f6cb8f44d9ae5a10c412484d9006a1064a8d87a519e1136612487a509b133c603f87b9114e1ed488284192c8633c47128d7b008e4ac404395d500b9136601a807f0f6e210c3dc88a70f6a441420c951b074610d493595db1bba011c958808700ba06dc1a38047010e016c08d84d90176205c6b38d6921ed5cb6b96882b23e25322b96c431006a530473a4431a52e10c2b95c3d32e3d5ca62958176ae4f20bc95d5725905a4aeab91c5d90c7e17ea316c5d90c7e17e2218c62d08625c863d28dbe895f12bc07e571f8a5a112aa3dd47b086d18b694b862cae370f4c22554cf8a564a529fac7c510624aea2f8c0350746106403f88f72cc249ac3da85f1220a2024045910f0236136440b90248c5b14ac316843127ea5c6c203844b23ee0fcc21394ceae3b443c6eb571b886218b49fa8dd9006a590c6f0555f90c2486c3ce53f5a7ea101c44f53f583f60e5413282291bb200d420c807f2de21ed4882808b0236205c6ed462d886218b4296844b07a63612316c52b08620e5431693f5252a362a9fac52b072a10c401a92952e3518b673892b30a5607ec218839524d646ccb78854308ba50dcaaf92db251608e431686d301c204549fa555f8a560e543688c131b1a49b408a88172d4610ac37d955f09921b4cb1c83ed0b2e08e4319571bac86364ab8cc21704cd5c5e14192e6ae2b5c3c35685d4abb71064aed94b6ae2715c435881a8ae2308ec39f8630ae1f17542e985350b0910c6b878430ae1300d43dc88a7008e016c3db88430f6a20b4b84848529b63f6ab87c3950a56021601a807f0f6a44143dc88a7008e016c069805d03a205d4132811b045202120b8c11b02e15c2e05d8347046243dab84c48f29ad5b6601a96d888635c2c30b803500fe14acb8485a304925c3c7388a8514fe10c489b8e6e8c5b18b43cf570f80b25c361d683d6ae175c2401a807f0f6e210c73895c31cf15c268fb842707e6101c44f852d0896533e8d78115299d5c1e9ad8e60a99f1c341ca817302ee1324a2b879f0b960994133809f06b618dc07d94ceaa1b00d43db88252a1a020a0e2c1c903895c161f883e908915c0e2038527293d59e6080811f2cf146be01a84c7099a117407f91aeae031aec35e8622adff129c08884ccaceb0a14b3a55d980925762221c4070a4e110ab7ec10f2ced4ef6203851b2779538e01a83b1257a150ca7154b58c7e105ca5a56fbad3a23dab21c63f2c85499604993c32c965b841729264adf31e946e356f78a3e5b9aa97c4790cee114cb4a952f022645aa030c1d900c2517293dd65b009249eab68c50b2d1d055e24081568bbf177cb6856f587be2a12b79c11909955bc620a850711ed3de608281011ef1530e08c94c2addf145420988f6a277176431d913aaddb00d4a6056eb8216566ab74c34d06222182b73c11509955b9620d9656adc7190432990d2adc30eac0be802aac17195cb054cc39986331c93456df894e03f29d9c101276513563568584893721c439844518ca218fc01a83a324d601fc8d988f70a9e15142f887b5101220b4228849b09aa213c1e283c310ce01442c856dd882e598ab6dc0352a355b662099136adaf045c26545e191462344a2e45df8bbe1782b6ac2c505615b4e01a940aada31084b2b488f8a3e1284447462d8c5a173ab67d1b902ed5b3634191ed0a055b2ea0a935aad931b1c36184fcad8f065c05956c5a4d2440c03b51ab807e46aab26c7870485039e01d80e72c995b0e1a78398ad83561c0595151876245442fe56bf905a56dab5ec36b1f355aee79596b98236478ab5bc45321e202ba3bec6570e061df2b5ac7cf27655ace01294a6a7e7176420e880aa25f00c489a855103b220ac89787b327e51be61a9874c85db1be417644eb893a13aaa3ec843104a525c42288a7108220b4209947d090a532ab58c17d0a81538e22e94e2ad5f17642fd56ad835a009405b53358a624cd42c856ab904a525ab50c5d90c825a82b54c369020659ec2478154ad1b0394b464bf3864e) (ReplayFast.packedGroup 6 0x101c88456d58562510413295e186a618d2a73d647011e08dc2f88c190076081c7ac83d32c56112c2ea81ad0a4e4d3a2f8c5f1006a01fc3db884329ce00d4aedc07f0f6e210c28a94d71cdd17c611b808f040e00d403f926b0f6a150c41685f10ba21624b6a45f1846e081cba3926b0a8650dc60c803b2d3e00d403f87b710861ed441691b3011e0e8c7218e8f0832535caed8505093257847c985f12de208a47c688170e7a1bec31880cd0b7e165c8a996a2ae8f023c01a96431ec15d1624094daae870894131535d883e10ac9ae544184725102ba0c11b01e9581e01a807f29c71edcb034ca3a9c608dc0fc8ca2a9c73064a71573d821a4b1260cc237183217bc1d683d3040e112c03b96af2db15bbe36286c10ba55b6693596d91509306660c87a51f6600d403f87b710861e94b0296ef1cb95cee1388275034d5c8606e92e6ae2b478c08d93e6ad5f58a4b8a544184760ac2650c41923c6046c9f38515288108de450823719413676887861b09a13286b578ddc846f3284b578035046e020c3da91051b0a375c9d193e72d72366211bc237080e5c840fd96af020e04046518d9d2786478c1ab88612b9e5bf2650d6af19415cce04d868cae435abcb90573187b6111ab8ec9350db21aa426757078b9e068c133539ba3c64f0c9cd96fcadb317d454456afad5e00d403f87b9114e035c0d889051cdd5b5672184d11ead5abe01a807f23661ed4416808f1c86241424294db1ead530613896d48f671ecc9644ce781ae50ea11bc8a119ce08dc8184ce7846e339c01a8ddd2982209c42297351b09339e11b803500fe092467388a12db2409ab52c03f050a35a4a99802502fa456c05b565b87160ce289bd65b1b7720b43da4ca3ac8e35a2650c08f1b5930663d2808f1e81305e8f18ed4846f08dc6ec82370b4600d4738890501ae476c3d2808f049200d46508ca31f165cc489b445181ae241211bc08f046e5a9420c88f70a2a106401a8cf100fe1ed48828e8f2c8636ec6de8c17183236c49f384510236205c6da56a59b0a08de01a8237083224148d98d89891e23da52bc4191086210442287b7220a229c96092b9028a4b2211bc7a51b12023c2d18249006a0eb4b21807f0f6e5b644218e5d1c923aa40fd94df2d4a3a8c755873d07ae28cc52b8a8b036e08da6c4cd891bb208a473891db0f6a44148879022a5eb1c0c1b683089b1308a401a92f51b1201fc3da91052e3936260478d812dde3622b53c51511ed4bd611485a3049200d497a964300fe5b6473756a58caa479297ac0350832459c03f52e58e5a48fc3af876515354a160fc803b2cbd45461ca92da9cd75ccc96d4ceb8bb2152431d927c99cf18fcb6e487387b644222fdc117067117ce37f91ae8a8b1c0cb5744318aa24542141c4152cc506d6286843282f35a943de412fad4e0ec2046c2290119023eb83812f086239ac450904524d6045401a8e8f0be600fc0c1808f02f203840fc93610032015402994a704e20a0c676928b056105e6b868e12811f151412480350746011c8ed890523661ed43dc80d308ba229c058805d011e0afc3d181b503c205e43f145f3a4d6339c822803507463a3c2fd86ff0be61c0c8419009084a045429497172dce126422e92e48bf700d42fd80ff01061ef428096af208517ee01a803f20865abc2fd887303f24bd494245fb806a3a3c21296af10ee47c48ed8e130a52101c2fd4ce7806a339c8228e8f2e1a40c2673c0352c8e060c1248d6919d6339c82181f92e623772735c431006a5cecb9e8549076220a42808e6b1cf55cfe37f97169cd7193c2ff87031cd55cf60978e74ae775c1c0978431006a085c08982852cd61bfc73a8549076220a428085ff0c9e39ea963d293258d5ce640484992e2d5cd632894b6ae2f14a420384cc8bef176431d85f6a877011ca1d5707825e538ab40c6c30c61538e935949d8aa215247db527f81c200e40bb838f04be49fc9b25453a93a570a954c28525514f560128013016d3f367e592bb1f994bbea8687c2a58700e4961408b883252dca10808a825f469c0974dcf87e60fac223412f825e17bca038dce825f04bc8d3d5cf2b952696933934f134a1b622fdc035074618f42ec85fb234e21cc07f882725de514a954d6b32a6544de01a91369ac712848e4412f825e10c46e78d6303f600d495490372c864122954c0351d1e5c648048703007600d408a80e1250a01bc22e801900aa0ebc414882b0a0247c49548083020a5abc7964d639ac607ecb8c80351d1e402401d928b27aa20ac8f8808301fe0414070806f00320154a5392a904e20a0c64292e6a7ab07ec01a803b075e1174961c1152509358e0fd928b006a46ec0fd803b006a0ec41d78543286e4b0c6b180e12e2e538a961c03500fe10643da88f7105a141424094db1aa24b0a747c65519e1364e03f8419009e1ed447b91b3105a4f52097ce8f025e10c401a97350a52101c8fe844b07e6109c1e9950d105e5ce4b8385512d02364c75495b71d755c1e6c18e5d00925c1ab9cceab1d7a56dc6ca57378a46112ab9ac12f2e1b10a48fe4e8f825e10c47478529080e47f422583f3084e10a41e991af1b1a464c6c98d950a121cbc31e8bf8accf0f4cb0dc0e100f104be6e785ef025e501e01c80e1040e01bc00c8115015e02c402994070712586ca9b831304ca05b428f84b32d22)) (q (ReplayFast.packedGroup 6 0x35d46bb803500fe1ed4416902729b611d401a8f9d27463cc230fc4512cca04548fe8529261e086493f445188a240c48d9845d083223dc282965d0e3a106401a807f0f6e210cb0392dd1f491146ae7845089c304140414451822a599420780e1258602cc0fc820322d6561ca16939e810b00d4aea83ad009a12ec02f8085284a00d46ee890501ae3d72042c035010a138470984511f2d13866c496071b6d02168d9845d022a599420790c1006a01fc3da8d77285e57dc86590092a0a3ca2026c04d0072081ca0380352baa02121b0c60d0c1e44b413382630bca561487c85ce810b12ec02694e71aee017c0428d93006a3d649d18ee8810b3d5cb039022809b00d4aea84bb00be02141b0882b189e0924b328d77006a0e8c03f91b30f6a1ee43dd9105105a209c3eb83b10d3e375c20f84d129b64f9c88786bd0a6206ec1a38c2f15f20134404861f111621b43f98234809b113c2708df71b6a3694242804c985f109c28d8d629057584401a95cb022a47f4294845d08da1194b2483f3075e5c5c411882b0e2220b48f8808315f235dcb27855d0d1a30fc95d8c2e95f32be495d8df7020a369257ccdf5020a36821b0c08500be00d448291db0f6a1ee48d988a7234e0d82275c297048d0d86416803503e6035c7ab41f3883e5762071c62f0f06173a042c05f097600d404295d501c6376401a890501ae3d62071c41911ee46cc282845d2cba1c7420c88f71b1214542898dbc810b00d4aea81150976017caf4840f006a0eb46bb961320125abc3dc8827075e117407181fb03e6081457c825904be02142678ea901a624146198c3706c1021620783fd0c1612d40428dd886c3103c01a95e920125abc3dc8827075e117486087b5101a045426484cf0a0a458c75480d3256e058448283611c22368c3968423024e13aa57ccd77081e0454a26860d0992458c754958702d62be2b57c03523b6020c0828da281c7038ca475399881e4e7c26787112731584e25d8115285e017c20791b308ba4304afbc41911ee46cc01a96f1091e144c4828e20abd3103c10d81190e5259a4ae784ce80bf017c73a8039040e501caf455f1855a091aa73c11500720384103806f003202bc13892c308ca11b42079617286e5994a73936724fe12f430555e9a366117410392c31c8639c4b5384131cdd509629493b987b6112a02fc05f1ce94cc628688f6a183128408a95f09d534cc4b604d77881e4f0c8f183572cca0ba443085e70c1535d628d9612982711d45f8c5090e5e2fc24d2cc5b18ba1a3202fc05f1b0a00d403f87b9114e06c4737405f80be46cc22e95cb1c85017e73884bb081e017c1d696f12d4e104420b841307ae3aa475188db11b2178c9dc405f9c8612ec738803500fe1ee441383b10a86229c8d983ad2de20f5c02f471f8826509202fc45d01c6175402f8a87092227ea071c115285e103c38f80e3230a50b4b8e471fa66202ccab6934f04361c7a454c3fd099d017e10281f303a2045406980db00be30546098d8d21de22a428f95f689775d3c25d89a5024200d46ba8fa300fe1ed488290c127464f9cb5c8f389aeb04844d295e921a235d46bb803501c25be41d78823105620b48f8808301fe4b1c0bb852321b24aec86052c781c24b1ca4355e9934a048420c96f12c0e23dc8d990d91f461414247848d08ba5bdc07089ff2b0a4a526c9c0351b2556c6ba294d6934b081c01c89a5280f0f4c88c807700aa03948a0c44b2dde101c29391092bd2499a4d2c9a50242581c81949a5934a46ca758d3a32d764f9a4d2c20708ba4b0c09080351f3201fc20c87b511ee20b4240975089775d3c01c81211d7e31b46388207280e12ec75883d32c5644642f88055052e112c20385272212269225dc1212ea6501c1038c7118da00d4b538e5126c201149498ea725864a5428f84b3097612f48a05407840e00e40908035075a501c1e991191b9e112c03b80451d4e5abc203851b22834504ad88eb8a80f0484758975311ee3ac428a94071ca15d4e2098ea69b1346cc01a890508323622ba7d3b12e9e5d4c090803500fe46cc3da96f91b725d5470e93e31c195d56213851b094247247065753824200d448291db0f6a46cc41696f901ae1214ba8d4db1f215d3e9d881212e9e385401a807f083246cc47b81210f6a20b424094db1c195d3e01a91db120a5d3c8d941718832535c0b88086ae9f1edc42187b5024220b4247848529ae536c85954e590865392921d24300f95d36211943aaae303fcab852518a364942ba5c0932e93042405756d9862a02dab14c48529b535ee0708d7aa9cf01bc9498266a91f0f5c2ea53f18f6a1ee488288a727e105c628281708c271ca42078612a7e352ac9f892b0a763048473b4ca390824b72427c425093a049ca4741219142213c0908ca3006a4ec408380830f6a4414a73902727464f9c08d91e31dd9539e0908e74a76300d4748907f274601fc7838c198f4e1ed2427c08f02423d723d3d1052e2917c601c8073276201da24fc8a11eb908deb9d826304ce0d3c8a994f6824308dc24f97490241127e11b8c190076081c09083d308964464b77807700aa499cb1496d886cf4d3c36c86a70359048601a94e7194617c4804810701061ed4882902302424e8c9f396b91dd104862f88e70809b048408e849f02aa021c4278367009a1e9aba4c3d32e8f) (q (ReplayFast.packedGroup 6 0x44c1974171916232f462d865518a233a4458803300fe1ed488281830bde5dc4664822919de05c41c4822527e105c6458803300fe1edc42187b5220a332411497710bde060c6778905008e1ee445394ab03a2034c0b8826102260892677d77119ee45446104cc9a21e337262dc03319e2502c62d4cbd9162313632880330fbe0f84b304c3b807209c413b80e12e9122c6458977b19ad309620c92b096b300e489848b191622d6460ec5a300992d6667788b12c8e33a4207803500fe1edc42187b9104e58bca2d8caf265a33ca5a8c21903f615b40d44acf8bc64c72458d77d18423074458865f19de5decbbe8acf2a72476c8d987b908ba229c01f978929a65a6a458ccef2ef65df460e8c25159e2d442b6978903a200c4bb896f1236622c4682845d008a46ac8604b51984a00c4217867905420a5410983df0db6342caea8b52959f2b3c14a82a1041610bc34486790d160a8c1eb91ed1876160c36d8b531a1633246a481d9082651f45a88b59090e10d261dc68b054647b401882950542082c03f91b30f6a1ee441688270762150c2e885892bde32f4bb98cff00c212145a84c2d8e525b5a567cc250cc2311c6169771085e1a2c15183d723da103c08a871d0a5624cc5678c3a983b5df4677977b189a307262ac03126dd313662a8c4d2a7315b46744c55983a5e240e88c21006254e466e4c1d98aa3074018940b1979315601b940b2f09313615082950b46084c62a978918994476003911c989b00d4678937318995e2613a8271007e06b262ac2a1052a168c10986890cf209d413982710b0600fc0d3821d0c0e298c5358aad05f63154bc3c03519e15e1661697732a76316abbec0392ef95d960859764af07178c207945eaf030384b4d577f88ea2382bbed77104e209dc0708115015d0cbe13982710712085c1974aa994d229841798a6e946f28dc55385af147128ee5548a3b0b5a2aaa51bc5ab0b6e28dabb9d77319fd5dee13b977104e25332bbcc5b319e15dde42188410f6e441490e474f8e9e1e5abbac06900c600aaa4ac4130c3f187ca2e4c7f806a4db403f80ff29292c36206856b0c152b161398101278631fa55bc4a1099d299e1b488d6828b299c0a681451619299e5628149156d297e52f8a6705f629e2bb9cc2d03b232f25d3c30105ee2e9a98ad3150c6151fe421947f10815b7e13982772dbd5dc664797712ee63142bb6c0412ed95dce0809651a9c60202b27c1192ca14fee14f82a304e609dc07a93fb2c9d50b610c942caee309cc9e18c7aa7ff4ffc3da576f805a54829e8c27504e24f429f8c02d08324fc2a16c1f928595db6235969aa87f104ca1f56518e525942bb5c51908695da60889764aecf14545395765894e593abb1c0b1059202dabb0c40f27d61c8c30653598ad24d62bafc6db15a55a4604982e52d210e161c286d8aebb1bfc8e24331842e0cc2b94d30b099d5a262b99728a27733ac89d80012d1221babadc1070c3e0202990c56926415d6610a953d0b0206aababd35523455d5639786238c4620d2ba9c40d074e0464394927708d64afc99b975187e6133a900d2012a655d3e93b92bf0ae60f722f6c0290bda100a1b0c1fb0ada0d821c8c39104c95ca6021840b077950fe016943eacbb1c74b2e4ff1881e3fc2b7cc5432cb95b0638f807ead771c7430656af8a32192421e4855883a11d4adb872f106621542735635805e58d2b24c0932d21506e024841d283558d60ee912087cb0f94adb5613955e52c451255f785820782af4d5c31086054cace862c89db1074397850908ea13b2aecc03301055726421945aab63187c03f554b882e598400088a3282a4b324abc957030a2592a73c6830e550316062847ea9cb14bc5fc461f8f6e5392078c475023e13a424e810310a2214c3e788310c3e03c2a5ad4b52269521e33e8582a89b0eac1f483fb0c2258d4307542d80765cea219c5190865501e308860d0bca160a9d8c50b291544fe359913ea55712fc05a46038e221c8c30195c8836b196c0da527f872a5ca290bc475078520ae01a8825105544fe89f936ca1af1c74b124fe58942103c28e8fe48c4721f43114ff38c8a196c7f94bc5978a2b342488be09fe31ca4b7f4fe58e3a46ba7bcc4f108f53c2639096fe9da71c54aa5430f81fa03dc187831704cd1f963f281e69d63521403f4ea988ca02540584b5797022f845ee85af16ad2be62079216954b160494849ffa76227fc8d3803500fe1ed40908aa5205244149d18af893ff01349d8974f024200d403f91b308ba1ee4413962f13fe00d403f87b710861ed4416910523663aa4b038eb121653aa67cc95b11f2137de28b815893ff4b0c08a81f913fd37d67bc8f09020e3b4a6ded3fb01f5368619380b495f35c5457c44978a26125a6b1c04f260133362038c2f0a361ed441192aa9997107ca1d41f7884a50ea0f5c1f703d60ac257ccf2127c630bc7994aa5905a3e4495d8c2f1f3d27fe07080390b460eb46668ccb1af6521c0bb85050b460eb41d0851f0a562b744ff8827108a535c7f290d70a9a1b2c55249ff875e58bc22e8ff101621b2c8c689ff090a2a52436d0830c92404a415c3b10a8618323f9c4130869187e002935a89d71c74295965c89770984228c29909d50216ab884cc80bf36ec95d404d806a12ec02f804d010a5754228408d82360232228c61f08a2) (ReplayFast.packedGroup 6 0x27405395892ada58f413889ab2b3e12c459240f59b7a03d2258c1c7096126ae1528b5f21fe479c1d385a307b626ac44389ac96bf2c940e583fb07d2182cba14b5d8b6a16c44a54b2b929a27ac2d989da81e70b241a680f32f8a45aa592cb5d16ca300c5af8c0089630734ae940f3869a0b2413880a309620ba433d80f325124552575c5a917b903ce8bb82c9069a028c258886101e6459405595d307d2133a1a4c2c106912b9e48d89190906249a258c34d09624b1460644b187e60fe42584ae5869a0ba2272cae515ce2c842728b2a95cf137c26e8b2495cb2b9c57284db15d55f1633982e8a2cb05ec8b257c3834a58f2be0c2c904e20ac40e081bd2ba7029cae9559f8382567a9f7c2cb15ba571c9f757bf84025502a0ac8a3282a536a52bc02d14ad5ece01988deaf470774bd944b187d612c2ba6c1232e994b3602792cd0c8a5e8a9b5c03526d64e9ab2ad65526d933362508cccaf7b1b548a486a50c155ede0918c0aaf634f9ca6d84dd08695ad60909004ad1f065cbcd559f837a00aa438c53900551cd634985b10d9d0d2630e875b06921b3c43887348de71bcc3a3544788ba5ec29ebc4090c214c161e6959ea5f70fb4a2340c7a2e20d7c09d813f249e031c07d489385a25c7234bc69727b64f5c4494851a5764c1489a40f1883603c2002c50b093a047c20d968f25f6214400296b4a8d70e9c1ed4bff8b665eda5b1c53903012d86a3580b4886300dc2184b5f8b5a2d825aecb5d17fe2d7c2d38b6297ff16d42d78bfeab3356643674b5d8b6e16ac2d88b5caf7717048cc48af8c3222babdcd18d0056033c23f48af8e62199444288aeaf6f06147db44b1981a0ba404984b1277d5ed6152829704155ece0938b708fe746c43db974510861fcabd8c0ff23614eee0ee93baa4b7109c92d57af8816128495f846b074e109caa393bd28de1ab437686010e555eb69ec93beaf5704043e687b529f145f608f810122fa53e2ae6d5cd2f531f1441895b6af4f00b49e057a586a20e62bd1d415296d4eb602793acaabb55749e84cefa44a33babd0d1c907fa204abcfc4092ef95d16ba287b4af3b21a44415599a966199240fc76f05ee0dcc40f9598af370b1cac342db868a0b6a8cdc69723364f6a8c3c373230e4f6aa6fd4df28424e9abc0d3a7284252e2891c02f22455b960ec81df1f6d2f0e3968bc2a79b102c9e65377881e4ddaa97c40b2a5d51361d3944cadc70e94b72567f8cb25b8a872c65921c92f9632c967e911b22345f251f3884a47ca9ecc09327b12b160838ac4ad3f00e4bc05239880e534a447c427247104d609a888ead0f014cb43558d84325422278c2c12b19116606684f08193032422c40bd883e02f22eec54f0bb94efe03d93bea66f0e9c99b50eba99e43aaa8cd69f2a315e663e187b728b95c4e1119712aab31b2caac529da2f651e2233c46725390efe01e857304020efc0d480ab0e35548e3db88432a455e5e093849d0a0e4bf2bcad21b09f95e4e253804108d6478c8ae816125a95d164169744af2300d49d1578f89ba402a9a0c04f0e7a10ac31a862f045216249a056478832591aaadc41b0092141caad5539880a54e2a88c3d115094d6601795108abb15749ac578d8e3a59a49bb578b845e518aa0cc43728324b22bc4c02d2cc15e16343857e900b445c4029218aefb10a4224510987a64422bbdc99f047959c6317899f249d52662ec9498a7bf191c11791c6a70f0fd4305530b8cba59c2976d1492b8e48a2605c42527bd2ed60858407094e14a48f19387278513c6278930a970b00449764b7f9786302c5da4b7d96fa2e142418b7eaee731ec05a50ab81c2044c0b65059a0b2428c855865d20a94166bb990530c9e4162bb9c6570ca6429abafd34f015d46b68d694daa5975514965863b0b16176420e8624ae93049c97e4d49a3da5d7a67fcef520a2049c73e4bf397e606aa608c2b71a91004e00d801300e505d61a7835b02e9302eba48c0b2e9230425e1cbc318165d2467f4bc38eb61d8c3aa8bc298231dbc60857498eea1d7c3b58c0eae830a8c345847aadb32ddc5cd875917394c2601a930907655006a008088adaf129ca8656cb894e043c264569189625a42b41d26d2731556eb658434a5f74d6c97d955aa79b00f4049810f08d64f349d7d3af2bd9591e2838435282a4aea9bbc71d26ed57be2158632a41b128490655adac76182aac7d1052251551e28d9682aa1f1f0c41788432a1d54e61e79546aa5f0f3ca6944d98f6a441497184d8aa1f3674a5b54d3884e543aa3ec1312919513e32c843ca82f103ca0b53f1838e14f42ce53d1823a4f9a9d7c11901265b649e1536f88d64b0a97ec42308ea4bf4a6d52b1aa5e11fa8dbc2d10d4e46ae3ca86d8a26305aca7b839d069e098a6a4c27b289e0792685c57928c9341601f958e99ff1d4c53c4cf7a5ca2a7a679c5e50a8121b6809865b10d91bee25086fb236e205a677c3a70816517a66ac03b275e01d2664c40f0e3a518265ec0472b5931ee35486d8945f28e4518824f145d316ebb88d1e920b00cc678432f86a60d3437e417182e23144bb888b1011e0cbc66b8caf008607ec9e8432f920a210c420910508325dc4458808f04e609dc1978c7b00f6335c65783a7008646a402281092e82021a197c7b72ee252a4657832f19a92416bb888b1011e5cd4bbd8d2e865f))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc16485d317b201b420786ef226108de48b8924839f0b240e7916b0cee19c4055963d24525624ab680a3032a174c2cd8271046e0e548a980e900da019478385cf29ea30040e38ae72e86574c200860a846f4cbc16481cf22d619dc055963d24525624ab680a3032a174c2cd823712362464490837f29e624a41e994f509fa2adc2974929809a429a490c1950146073cab69589046e246c48c932f059245ac33b80ab2c7a48a42cd94f702d647b427e491fa7720f7a27ec4e509fa0134850491b8592073c8b586730ce202acb1e92292ada174c1388353110e1d243a594f708562f5c87792b492332bcc3b38753167524460268e9e846f073cab680a3032a285a0e7c1950146073c9a78911046e285a488c0a3032a02ac5064237891a08dc0ca80a3142108de0e7934f059202ac0ca80a3051624642e9816b17b228d403688b9046e574a0e7c2c901560654051828b1232060c04e80a70ba6166c124839501d201640368065039e246c48f8793046e00ac488892112520b04278917f03d108de05380ab032205ec11b86c7141d247e48d82c901560654051828b1232174c1ca80e900ca03cc04e80f500da166c13889172ba65f0c0bd888722a61b1cb64891d89ca45da48bc917091a247248dc5d3014e0b241ca80e900da01940e780ab032a028c14589191236247a0e7c2710d820b2c2e291530b7e05ec0e78ed0923f0b24145891904e22c744928b292ba612040bd8b230d8e454a48dc5d305920e540748065014606543ca89252ba6064458049199232559c48d84830902249c8d5891ea2ef50dc6b5516583f601b40c6946b2ba52f6e25885cf17b5073e12d81ce9a33173c1ed4541809a3a620cac19501e64f0a0cac1950a8245942e9859b166a0dfc053809d01c251ac0e28d19020a32220e2c2c929825f040e282629d9b041c0828ecc9da305ec0d5419585924a44768963d032a1ad4a2a96770cf602742b6916501fe174c05584cb0e560e54b66917703495b361f483f9099159de154916501fe174c05582c902d628d4a7b95d30f260fa41fc84cea8ab0b249488ed10d6a58f42b081950a82459407f80ab04e249b4131834f29820724ae983e924121324267870d22614a4607f80ab059207ecbcd820717b2132a768c54104e250dc76885cf2ada4a449a7817b22a53b46768854181fe174c05582c90a8205ac9f0929f23fa4afc07083d68a8315041f4916501fe174c05582c9081e1bbc26595870322574c8bbc06501d11bbe2e982c9146a574c0c882248a8303fc0558541099e0fe42a086ef04be459407f85d30b3602ac1648271099612845ec8a352ba6027459a81912c565f0ca1b956d0a5e51542e746ef81fe02acb3b454181e64f0c07f82c92b0e06440d091770432068c358825f22ca166c0558271166a50dc26492fb07f21bbc936872b0a8251562589152a2ef459407f85d30b3603cc1648bd9146a1e4cae9932f29ee0fc41fc95672b360d4c2818b35223214ba8b2c0ff0b3603cc05582c9003e0fdc00b800f00f60fbc1ff916522ee05ac5ec80f5166a446426786b12b0e1e4c10c94f70a5e1cac1a996cca2ef0ffc1f780ff230545961ff83ef01fe02ac26782c90156174c1ff83ef22ca2f643c9806d2261459607f84c89eef33b4a6048a987da22a22e9c59b01e602ac16485d30d621aac35a80a32786282c265816b166a175410380e8981b43bc2ea45d3859245ac6068395269e174c2cd8f76981b0b2460680e88ba707ec2ea85d303463b42606c59b0592028c8b580ab181a3dde93b8f07809a406a606c2c91b7a07e460685d31da330041314dbd8db256143ca84ca981b07e4b778271034617c42ea83810db12cd659a8f07020e3b4259ac10502023dda599c6c10d861e5a57ac56d0ba92bce59c8b3d0eb62cfa2cdc5a30596166a578caf516662bc42d58af2966716dc5994af595ea2cdc2d68b3494771844b34945481eb0d4407a4a37839a167251ac06517b126ae22d86fd0d19221e36183532981166e51b89ab110e098c2cd81a3146a28ea550c09d2dc2167251bca3b110e300451b4a3b910e2a846008a3b164930061a786c50396530251dcaa1110e168c164827114761b14a20914a81eb03d409c4bd982d603a2550caa1110e098a550c8870b3626ac0c881a311ce276c5a98c011649221e4d581f9272626ac0ce859b059209c41bf90ff1541166e4d585a301560b2413885430b3607e45ec837f21fe221c5edc3db07ba101457d4bd98b3626ac0fc93928b372f6c2cd854313562f640c88b2516563006ae984b116bb019402b4b2b8a862d745954bd9935600fc4d58543035605ec5ec8c0129ee0aa411b4c018a8609c48a986c516492f662cd854306fe2f641f48b250d8a12c4a604bdb950e16d45194aed95da16d458a4bd986fe166c2a18b250d8a53045ec83f109612f664d5854316a602ac57d85a317ad166e2a189ab0156003c01083ef03562bec10c8b53164a1b14051840107fe0fbc1fb89ab0b4602ac164827105162f5c26484cf0f2653dc39582a50d025b542cd4bd782d6038422483de935702acac489ab07de028c5b7c3ff099d2d7e49285b5122126ae4d58b5e96cb221c5ed8bd70b562f62443c88715052d7e164956d2c7a168c5af825f042201b45b74b5f859245ac33a956d2c7a168c4d6c59d164926ae164916b0ce2) (ReplayFast.packedGroup 6 0xd3c51e8a511482293c50d8a53145a1a443a98124868b0d4409c41c180d20c7c11b816b01560c74267840700d6071416f88a90a5e1e341be879501ea1b14a1b806d0b9903d60348289013a029c185831f059209c40bf80c5135501ae04e823700d20c7418f806b01ea146c20390f108ae5ca207ac2c900d20c7c11b806b05960c6c07a80c528e205ac178851d073e0cec1a78a3d149a29445278a530c3a1a443aa870881eb0b24034831f063a08dc0b580ab038a01ac3639567050a029c1a2830b27860b2c18d82df29ba0de4a6084b1164a0f541c0406b80d20b7c18f831d046e02ac272830b00d61b0c0e0859b07d613f41c580f50a0513f61648069063e08dc0b580ab063a139416f81c10d820ab415486c529ba0e7c28e84fc8b370b24034831f046e02ac18e84e505be01ac0e086c1055a1b14a6e84cf09420e2c27ec285041a2c946b58d5b2de234ca1c5c16b071614ba0e0c6c10d8a53740b584072bda0704223806d164907066548d3319123534bc88c6880d708dc0558069063a0c7c03583530f1a070428d8407249e133a0e0c23702d601ac1a982df05921e341cf827123ce02aca6e81c087032bfc0268f8302023c4a0e0c27107aa17c2035c069051201a418f831d046e05ac05581c505be537427288a90a0a01ac18d830b0592034c13882d30756070405393c31b7a0d140bf835106fa0d24250838100ca29121c0c3ab005614f459283811f06426c8448f131d3204049d643819f6e0e0479c90d922fa3e8a1c0c551170e2e5c2418b8c8693100c28184070a5d05fe1d5827129824a240bf802a868b567ca608379041907161f78b6e83831a041d58687007654640e28b6f03810b7e11b82dd82d64e4a169d26d13550a2e0f68ed0846f01a418e831f123107161f483ef038300ec031937882bf0a140c095d280d701a418d831f0c1901a6164806b00d202ac0e082a5072e057c1cc87910f0e05ac0e283812181071606281c4839f23c4465824d1185072624688f483830b240358069054a0e5c0b2816b123103ce1a282dc80d30b7c2d182cb05be028c04e81cf00d60b2403480f307de0fa40e097c30ba507060e7809d01460b7c035806903822d7427e41c18592073c05181c105bd01a62d182c9041a0b4c034806300da06344898915005503ce16f80a3039e0b2407981c18e0a58f2079c1cf01460b7c57885a3059203cc8b586750b3903ce0e780a305be0d245a98af101562bec0e082df0b460724154888700d603cc05582c9046e28d4145434996be239a145d3f1051508de3cb839d01c2247a0e0c0ab00d6073c05182df0592561c34187050382029c2d182d300c601b45b28237154107060e081c9039e028c16f82c92b0e01ac34187050b360d444438349142d1c162d1819d22e62bc22cdc0a3039e02ac39942df85920b7c35887050b351cce5068695142d1c163c886d88d7315b42e7459b80d60b7c341859b0146073c0558a11091a2832341c16b0f260e722cdc1cf0146285a16fc59b110e0b7c035868301c21e5c1ce4683814602ac0e781c9059203a41c186828b370b2448b80a3039e0724154888701e602ac13886ab2ada064436c91b901d2166c45c828a8b37019450542df922e028c0e781c906a20704443806b01e605ac1ce87510f2a282416480ab06764f8448d82df160a2ba45988b1b165a166c0928aef032e5ed40368b1285bf1c1450a41258dca09ac35c81b70582564c448880f2396201c399812505bd1c1616480ab06764f8448d884d16121b84382484d8dca2864382c5f50d324624455884d0e09246e5838b3f16062c7c5978b39167a1ba434f861d0e6222b444a959315ee03a40368b16923302ac2654917839e028c50346ef8b8a0b2a2cdc6950d362cf21a4ca091432166c50a8a05142616c41a44683941a4d3ca7645d39426285c2da8a048b37284450184df143113f65768b12839f07241a880f301fe566c0e7816b088113961f39750839f03fc0e4835101e6073cacd8441888204140838eca88833b8c0808f5285170a2c04e80a704e2574cb7083f907f6559c4d541cf80d6221c0e482a906a20e0c0e7438187ce0fac27f41cfa69e03fc05582c904e2132c94f86b12b0e47a40e7819102fa49b457c83808803404c805850d2011073e07f80ab253e47a426586b1269e03840e78af904460e06395868321e2291a0e7c0ff01565b341ff80572ba50726164806b072e53040b2816b0d821b1c1cc80ab0996071638e8223148d0706035834f047906561a781c9298101ae0e783e907de174c2cd82c908820194074837f00d60704be086711eee07ec8b5406b8ba6028c0e7806b08021104164806501d20e549a7837f22aa029c04e83eb07d20fbc1f381950b3602ac27284fd27c2071436386c323aa0e0227ed15517b6221ca6084ff0d8e2472272d63d22d619c4a6081cd1a3111062e981cf07da0fa41f783e70592574c220916b22ca06440bd888704c60d3c600862f048d110603580a301561ac426544018816073a1c0c4e519c903d60af80f480d7073c1f483ef0ba602ac1648bd9146a01ac04e97c329d610041c081cf07d20fbc16485d3146a0274be18bd900d601b422084fd038a50dc1ea44fd88021e540e783e907de0b242e98a35013a5f0cae98bd900da166c138819122d619c48a984b10b9e3c1a200c1cf07d2)) (q (ReplayFast.packedGroup 6 0x1c5c90447138e261c949044a1383b200bc3e04a0d854a0a5c1094a0b806a1ca4aea860a940b06dc12695f6939b0dac12a49ad8bc61024bde49ab8942560a256c4ad01ed07d6103928b03e91f7e2ec87de90ef445c4378877220a47c4894800100fd25ae08784a723c64f6409f495f894e249604993dc924350a498e491fa7ce5084ad1491d8f161d22079c6e501e5246e16681bf0415246632f8fa2922f025401f8119050a119405b49158bc655a2489c3fd273e4f12475c03511d518a6211822f0e5e18a2475c8132941239e2a1931c8f83011ca5587c1225122e602095b491571964a05488787a25a2242ac5e32c3d1f7e31d87de909b15e49f6931680bb0124ae2805c907f1b2c58a43bd880a0f341de436184320d823f2c2690682445433c4733869a1e4c188839a89831304ae8470986ba1baca2882432f061caa382c2d10dad1a2e168879518f51a06142803f2d5919fe0a892af28cd19e634e830104f514f635495e4870309c4031831b05560abc95b9204819f033c5ea42dd90ae200a0f2c6a1030a53fc0f242c98de6464c30841f583ea015402996c483eb01c403981f52205059e2848854815b0e5491a40a98e0a028666889ff05920a7c151827302ce028405696110a524f0cae58141015205ba056c0a1014e0a54151827101d2573c05940a185920e040b380ad01420b740538679053e0a5433f85290232130c293839b0db214f233fc2c90812534a1c0c0a70422334402685a307b50b766688679052a1a2c151804d0b4635220b3c2c9014e0844668829505460b74a23969b01d2059c60e93b885bb0b2405382a1052a0a8c1388277015e03a429491fd2e0a0e02164c2c905b9115e2d88a8682e31764212883e814f05c40538cd108ae1c14628804d19ba358c657445799a2029c30b82a1053e19fc0fc868107a6499c12384568e0b084466b4457889609943ca8456814f08440538cd6868b204c3da40a7859222c4670888f014d0b260908cd082e30b2408a8378814f029c1a28cd102e2023c16e417199a208440b88d1e868b029c108870507a61a04b868d3718e6353c6b792bb199e0d146bc4705814e1bbe294844a8d030844668942d03f200ecb4b40a799ba029c6474345905e2094b1740a785460a7c09f8211014e349c632803527461bba053c2a319a25dc410886890cf20a8414a834527c6318462b8c7308520f4c4ff859d285a575c2f184090c5e18cc05389cd0f0a182a1a2d77127c633441088c6118ae31cc88589fe8423334410891f5068908463408705042233a2382c041079a10141d382a105460e0422346efadbe321a341d10719791a061a28cd08cfb040408e8a028a7b1a1414f874b16fe31dc6238cab1ae62b149e9421185420a8c02b86890b46167433c82950db60e9c10891a911de23ac2d588f28703015c1c043b788ea2fd2108c6890b460a842ce8679052a1b6c021821116ae0a8414a8043076e084429e45d588ba5a7a2e9c5ab11e1166e1e9973685a7011c169453d8b461a2433c82a1052a1b6c4d644fd845212c68b391da891b00d467544578cf20a5436c43b3844228f21c5c22f084a50021c0c3f723510df6027958e86f309c413b8b5886930ae48cd434582e2338216ec8b119c10b4e88294c685935dc467041f194ca0bcc53641c1868e02ec403417f92be2584246896a81eb0eac1fd8344814f0f4c1e78582813b00d48dd83b280d31bf4904406380d20c7418f8063123101aea0383a080c701ac35a806906360c7418f82c904e205ac05580f5038206740bf80a7013a0d241bc82dd00c607c426783ef05a60fa4015839f0a72446c2bf42d385520b4c5b1802a83e30a940f8839e86f30d2403581c1013a029c164817f033a02ac35a806907fe0fe41f5959f0776161433e853929825dd41bc97b4869301a418f831d063602ac19d41c181ea05ac055806b0d6a01a418d831d063e0b2414281c117b201941a4837d0a5e22a427281c5094251bc2c283ab0a72574a1bec3d3079e0e821a4d669081e133a0e0c069050a02ac0e0806b0d6a0c6c18e831f115249dcab4970f07410d161d383e90c22161219dc8a92ad105fe0368bd881eb01a4142878d06fa05ac055806b0d6a0c6c18e831f059222a428e80e92ad203d433e857f245e161207ac069063e0c740e288a9013a029c03586b5059209c40bf926d01e90b4eab382d2838301ac37781c085bf0d4c3a542d3874e0eac1f48a3b0b090a2e1a9878b073d08de01d828a83831aac3608069059209c416586d9071a0df407494c1036707d42f8415f88325062092c3ff07f200aa035c069063a0c2c18f82c904e208dc05588a905be0714035812507f2128c25284a121e24564053809d051236f40af837d036601b451a85cf286e00ac29e82d28367175487f85cc82bf0b2411b816b01560b7c034831d051236f409284a1094643c4035831b0a5e0f4c5be412580d20c2cb248069063e08dc0b580ab063a133c1f481c505be139445481c10a3a029c04e8345024a018cacf88870692057c34391ec824b01a418f831d046e05ac05584e503820b7c28e834523ae4d3c03585a30636016418582f1067604941bc94c1036629445208a4f1436281c51686e501e60b043f24125a69e0c7c2d1831b02d60c2c164812486774d3c18f85a3063605ac18582c9049204961cf833b06a6) (q (ReplayFast.packedGroup 6 0x27da779c9ef0eb227b24adc5c51361180e47883e912b60fe401183f10c063bca4d3c9a70eb62682779c3f11de6547a876cf8913461d9c4d04f898eea1dbc4f84ef387f60fa430585c51ae53b463ba89ce9ae703f46a8c8f50ece23e24adc0fd07f60fa41d4860f0c224674375896912e21d8c3b0875b12b6258c8db896c9a335134375952a942f0fec1f48a1681fb03f44634b17875223d42498487116e53d447047ed87d20eac1d48ed32bd903f668c87ed07f20fa41d583a901fa35446a98eab162e42dc20c8ed311ee14148d74b179a3246cc22e80fd1d56354c6a88d730fda0fa41d583a91da657b49de8b1681fb39ec6b98d1929921ed488280350fda4e8c9f3811b1de60fe407e4ccf87f20fc4ab38502997b19643df4a67a33a182a488c64d2cc11fb64888a6711e240b43f69013197a0fa41d38015003a0fc47689119088e43b44948cab199e3d8c083936d0b6223d2667c3a7199d3b4648888f1205a404c65e83a721e23b447c48e051d3e42b4a8b911b8f6a3676882882d1b393b46533804d0b4651aa4a3c5a307560e9c4a389490b6616dc4eb8ed113c543c63f683e907e2111a488ca6711e21fb465e83fb07560fc487889112236447c31991990b3a0a64152839b04c9447e1f483ab002a00741f882590472111c2ce8f9b229a01bca35511b9222299c1d38928922343c4533902d0fda404c65e83a7002a00742d191191221445e027936a9223244402684d11f12381441787b72a2d43c6533902d0fda32f41fd83a7002a00741f885890c6608a412c90f10b46446402689111f12381420f80d7222b00b488f50f194ce23c41d38929128f0eac1d385ab0b5a16944a68ed1128d43be2d585ad129943b61d58015003a46642ce806f054a072ca7b82649f370fec1f8863313c6096479cc5b712913b463538bb294cf32f41ce90032026299c6b94eb1838616826b7c8ed0c3223f23f6d013197a0e9c75897711e7235bc80187ed211e041c9b681210a863b427bcc1070f7d1fb67588f391ade400c80983a70fda3a7c7bbc1072ca11fb63f68f389ea71ac40d647ed997a5dc41fd83ab00460fc408389ff0fe64db463c87ec9e7332f41d38f931f12364c7214ed187f60eac01183f11aa64ccc8644eb1874e426401a9013197a3e6c08380830f72209c6b7900313fe01341d882190a9a3fa26dec56d043d368635980b69af327644a385b713b535ce65e8f629adf404c1248cbd05e20e745334d4f919e0bcc46941c1836e07043f181e08fe71fcca3c4d498a86587268cc3a7204134161fd83e90436285a674c5a307aa236a65ecce9197a33ae1d383d711b533a665e8ceb19d2038446d83a72132005400e8d0499d733a400a801d11b633ac0708d0580de22dc2e588f5092246ca675cce911b60e9c00a801d211e104c070806f116e4bdc2e58fd911ea00cc24988de99d3236c65e83a707a933961d3966c99bb077c3e04ccfa15a162c4764cbd8a525c12657c5d9293a49f2655c015003a554a0e4c1c911c532a69ec90ec834306440d0802a830300ac43881a50301323e02991ec99130a6c8df4c878caa192483b4c778cee539a18bc51f252903f601380f7062e03f2639c5e3085218d204dc09b2749315e28580f098a3102410c8610988f00fc142821d02264802603d219284253ba04dc277013654aa0dac4150369300632d900297c716645edc42917b32ca48b9862e97af1b143608b56973f1e443824b9594662f645424b9397ae2e7c5ca875b17252f662db8a868a8315047424b9f8ec21dcc5cf4bd797322e743ae8b90947b2934516824d14792f56152859d133d21c61d588708b3f16742cf853b0e8a10ac31a4a4f816a293cab64bb38b0608642be47b3ab6e1ecc41b4bad8c820e2c117800122891e0e37586a50f061caa5c5c36304a228ba55fcabf091e124c5c54b97852e0a6414a829d05364c7a5c6c97b0ed625e25c3d237004a5a32403c3d10b390d0605d8341100d246e12e891a85bb09ec16e90f28fff1ffc13f4b7f8ede09441b94b7d819a3de25b7c3292d1d2d8e166825f07312d7e162831b072d199630d95952f3a19925aed1750c192d6625084cc8f7f1efc0404b3f8d521c1259ec2d10db12cee0138015015d2cc6162831b07312cbe06d8062965b473cb394b298c5e072c31a4b2397662f8c17b8bac963f10341dd4b1da7e216741d5802a9637178c3174b17a17e5eac792466b88ca11b491d455b86d2041c8a145578aae19ac2ad4b15845e407a589c03d24c10fae1f983eb0889157626788a907f21572584c21d0c1904be2a4812e960f4afc8ae92a5248d0cee394833a960b4afc48b92d28ddb129437684ce96070714ba9433baad2244c19d4b0188323ac257fc5072f652bee29587a095ef14acab94ae795ce4dda579ca9d15361dac5394af1a90a5172577c50711a12bb632c966095d34524ae394ea91a301fc468949a95cf4c84a174009a20a17644048009225115762ae860a8c47162c31196528def49b437b4ab78c960e2a550c07f220e44a2536c04926b6106c2c5975494cb49b4231922528dd294e14d8297027d1806300860508052946394833a949f36840584a478082102c23593ae8abb128c1ff83f30ab928ee250851d0df6131a51ac58b2a7a301a50cc2c5059a06b250bc7130c211c96018961c8e2f0874682470b8e16) (ReplayFast.packedGroup 6 0x766121860301fa0e9c48781d904e21ac411f855324121bac1b191308aa733f41b58d16847f09c41b181d1074e0fc419487130d8a0aa415686c319fa2c6c11f895483b3090c0e8860301fa0e9c49f855303b225044bc871319f60dbc64a497999fa0dbc64c494183a226320ecc3a712e61c4c67e8c2b03b232ea2a9c24303a224fc30180fd074e154c4bc894120960dbc7b9898d81c2005400e806e92f3180c07e83fb07d20eac1d3802307e20dac67e925492e733ec61481d9196d25068258df303b23f2249fc029002a15b40d6455399f60dac68a42438aa6090c487c6c107f60fa41d5802307e224d413ec29524a9090e49f8553048634642d685ef01fa0fec1f483ab1282243c87d835d0c1e173ca28863716de09f43bb8775139613bc4e08483129b12f44dd427d93b6278c4c689830a620ad417986a104f9243e07e893f121e44c24a0c93f121e03f489885531a3224fc12186030bde03f41f483a707521b0c1ae86eb28a2467467d8cd706de496c64a493f921e25042a980fd133a24fc8a289a6927f243c2a98941133a090c07e835d28a224fc8a289a0927f1dcc4cc84ef132a120c25e89928aa7243c68c80fd2356243c07e893f1281090e48780fd048625042a9893f929e1dbc4a5455381fa180c48782431282154c360893f074e1a944a58763049e254467d91768aa725044a687751295090e4878d1901fa2adc2a989730486453c5c6424381fa45644be86c307f60fc4389829f048625dc31987750b8225e28acc76312ed154e55b890f01fa0e9c8ac91d5237e1b042a951d5874e1b0c2a951bf934e44c44ce51b986be090a8accd190c060e9c8ac8b14a35743b48a7c3fb07d2171c3054b159cda2c547fb4ab781fa180c4878ab6a28b0b5449a4ab7874e401446b83a706d63fda533c76b11e9243e68c860307f60fe41f483a911860b348a2890f07320aa414f8353069a1bf4533490f8c060e9c7fb80271a32230c8a2914f061a0fe419080fb0c0603f41d38ee5121e0dec4f983a7202a39b40279159156e407a8acc3fb07d20fc431985bd0c15243e16683a71eaa0e7c0808351121e0474736514f87f60fa4308514591860b3430191450e520e628a2c3532b0a3ce679c80fc9f3746f40574f3991e223d43ad88fc99af22c468f455399ae1c4a13ec55310c61ea413e4d198b5a341250bc299229d275e27784788b5b168c1fd83e92f7a0e9c30180fd11e2197467d85a31f3616b48a290ec8b63278c2d889d68b5b168c30183a701fa23c432e864320ae2f547cd85ad0756285c14c82cd0b3a3ce44f14bd587f60eac1f88bd4942f0e9c3018cfb01fa0054013839f07321c4c50b876916620c84527c16b015d16b668c85ad235603f42d18f9b1a3216b42d785890c060fec1d383f122b219742d58cfb149e26844ed899f0c660b341cc81bf142e066c106515981fa34642d686cb13d53e6e1fd83f1295a45622d7d0ef0b5e27aa2d6c5a31f3646e4168899d0b5a250268cc5a307f60fa4bde8d18a37716942d4894a9a3334648d5c5a70b4a27aa68cc3630c0603f48d58d18a3730b547cd4d198b460e9c1d489eb21da276c32e89a70c0e33ec67e8d18a3571b2c07e519b8d8645de37592088cf30ad433c4bb38ea623d25c6cb8d12e5293e1d390570b1641324a3c6a70b05180e1248603149e02a41d5859907f60fa45d9860f0c1645dc682894713b2169c2d489eb22de252a4a3c5a5128e16ac8b789daa2ef0fec1f482490c06293c0548bb30c1e182c1d58599074e27844eb901b128e16c48b789e2976703f43018a4f176651348ac83a922ee54aa8acc3ab0b320e9c68d8d3322b234e28bbc60301fa293c5d983fb07d21c443085167a2ea069a8b2c5ab20352ece1d58599074e2ecc30386a721da097c80d894713d627842d7c5af1295293e30183a722ca293c80d516587f60fa4bde4f9b87f60fa48cb86d70d4e182a527c3f107f6293c2c486331f3616b42d5894d04b225b27cdc3f1149e16241fd863313d616bc4a5825912d1293e1f883fb295a293c30180fd07d20eac1d391651f3627848cc859d16560a8414c82a5165245dc4ec4f9ba2ca293c301824901520fc41fd94ad01fa0fa41d583a71f3646642ce8b2b05320a94594916713b645de8a28c5121da58ec16f925b07353e6e1f883fb295a0fa47cd914528c1459e07e87670b6e45144a7516581fa180c8b2865b074e405a8b2c3a707aa26c2527c60301fa0fec1d383f1149e34cc8b294ad1a7145961d38d1b0d8a45662c5864313c134161d3901a949f092452746038492180c8788a4f81523412301c0fd07f60fe41d383f10c06293c14e82a90d821b0c69194ad1a7219244f789eb0e5e1d743af8d2b139626748eb8163073545562e288daa2a700b48ed87b7017945161fd83e90756008c1f89254949f0fc41f4824901520eac1fd802324aa0fec1f492ff0c22182c2b480fd002a009c8a285c52ada1b6416b8a4f015e12fc4d4432f87f60fe4168832f073543b687689ed13d61dac4ce51459aa223c23b4c769139e27443b389ca924724ac4918767124d1da63b489ed0ee627c23b4c76d0ed227aa4d4c9a9136a1db44d851438a0a237a898c9a713de1d7c4f5511f92fe1d944c34603849243c40548602a1e30e9c66c4ef392e225a43ad896c934f269c3b1877513e927de77987630ede)))) (q (q (ReplayFast.packedGroup 6 0x22ec261832501fa451426a455393de1d944e544d592961de44a2432d8d820eac1d48ed3052a24d207bc3230d4a22ec26180f70a860c940ec80fd074e13543428cb70e560cb44ab44d58d4a1b041d583a707523b4c90487830de2447c0c28fc905e626243b2898e864703dc1918985136a135445a894e89ab0c9415a81d901fa0e9c0c28fd509aa3edc2df89ed13ca094431e8ac289ab03f432789ec864703dc19288bb01fa0c8c3b783a713020c040c281191f910c8e19280fd0ede0c8a07bc3251176076407e855307560e9c26180f709aa271c3bb89da81ef03dc4e3877913b1154e19280fd0aa627743b789d88aa703f41d381d9074203b419280f71f121c4a192c0ed11ad0c8e4a582b3916a26c2147c3a913ad070635a85848357219431e887481ef0eac1d380f682c707641d583a702c61a9c2a9857c82c700a400a934f035a22d44da40f78d4e1612079c3ab074e15f42c285c72c8103c607e83f907d20054013892b099e1dac493853d2ebd03b607e83f907d203c40d5816906460d4c076851f1126514449140ed851e03c40d58169004e0c8c1a9801502d603b4159839881db03c40d58169004e0fe40b180f7051e0c8c87e816b01e6168c0ec83a704920c9446388d3119622fc45b825f044a09ac07688c30306320c15f81c0864b096c463432381e206ac0b483e907f2224c79c431f890a27020d5c0f1022a03c40ec80fd07f60fa41d3801507e2009c22488f10b5a52b41918271058a2cbc05886b7241206ac3758c7b0ed106ae07980fd03b20fa41f88449074e23c42d686fd051e0c8c1628399004e03c4597801526ca07ec1fd80290c5e18d418f85b904b606aa191c0fd03b20fa41f88449074e23c42d680f1051e005401380af016e090c167853d0d5e1cac375831f851e03f437e839907e20fec31a825b17250a3e07888c706360c84191824381fa005401380af016e05ac29e876881e303c4478420580520054168836681e3090c1fc8027051e0814487831f064a097c12d9705111e1414261873301f6076407e83fb07e20894407872b0dd618d4078863d1bea22ea407c029002a1ab47a9473387f2009c1a686f1247a1ccc52980f6864b03f4779880f06a6146ca28431f921e0a3c07e8015004e0c8c192831f101e12f405b490fab0a0a3a102c28f03b203f41d385ad0dfa0814168839b10e70c8c4634205851e03f40ec83a70b5a0fc41fd94ad18b60eac1d48ed301fa07641d385ad0dfa0fc41fd94ad18b60a3c12180f3002a00741cd94f705360814439825b00de18d4375872b0d5a0f5c606487381fa07641d385ad0dfa53dc14787ed1676130c407c9630ee625b23f6c31f22710a3e147934f1ae50a3e07e828f1aa11bf61fd83f10d430d3caf040f1874e42347c3909f20fa03c478b428f851e0b44301c015004e5dca2d6c5ad0caa18f484b45ada12a1924854428f8a7a0b44147824301e60fe41f48015003a131c08c839b2ade53cc1a99119199e14ba2abc5f512c90a3e07e8b3b002a009c05b853d1aa1090e07e8015004e0e74147955106360c8c12183fb074e0fc41a783530c6a2c544bb897d0eaa25ea147c1d901fa0fec1d583a707e20a3c1cf82a5069e0d4c31a8b150b4225dc4be89750c32415c32b90a8851f0e7407e82d1059e0b14147896f12da1d9c4b4428f802a009c19280ae81e723c4013828f01e60c941fc831101f6076407e83a720b20e24682864f1f0a3c5408088ba81e71b7407e8d5101e625a215cc4f522e103ce36e828f05e2076407e83f907560e9c00a802706360c84186832301f61da449180af016e05ac8ad80f320b2097c2b4855681e703f43b4898113da27ac4c589d90ea60ae4acb89ef0ffa203c07989d312610a3e0ec80fd07d20eac1d383f10c0623c42d68447051e466412f88b512da45944b3428f874e406c07e81d9074e23c42d697050c060eac327864321522f54350828f073608e4168859d21de23b2350c3e9074e005400e816b00de21ca301c1d9074e4164478428f87f60eac1f88bd50c660a3c1cd45ad8b5a193c32a90928b5b428c32d90948ad32cac6bc428787560e9c0148015074215f414381a68aaf0e9c7c18d2f1a66040478996910fda11b490442b3858a02ba147c2990b3909fe1d38015003a09f6b2f966c83b316b41d381d92035090e937839e83b307641fd83e904fa182c2b48b3d07f60fa413e860b0ad215b40ec860301fa0ea43b4828f048609fc878919c84ff03f43b482b3073a45ac0b5827e8487076412181d10c060e9c00a801d053e25cc1cf816b00dd0ace1fd83e90c220c34190831b01fa1da41fc8015004e1bf41a98a4f073d0a3e1fd83e90c2207643018015004e0b3c162827f064202ba13fc0fd0ed200540138f9a84fb231c0ec95850c0607641918a170486074430385ad0bde03f41d583f10b9e09f42d093f9069e5b0c59882b3051e09fc4ef89d90eb6276a13fc1850d42155c43187a904fd0a3e4c089830eb6261a13ec24303a2181ca1b81d90646180c1fd83e90756008c1f8835304fa0e620ecc1d911ad07a60768f0283c707a414781e28aa717144da41d9874e07643018ff683b3154c121825103b20d8c07e83fb07d2182c389c95b21d9154e07e81d906c643b48a688892b8e08fe00a8027016907662d6860301fa0e9c0ec8d331a5e414c389836b20f5) (ReplayFast.packedGroup 6 0x10bcb8284472b32199c29086170bea23a42dd8d6f0f1a4c4446b84ff11a5136607b875104920fa41f885530b4623c40f18ceb085e5c1422387950f1216fc46b88fd09b223b20f1c5a31186005400e805900e617142df88e911da1a642fa81e3030a231c4678555030655b22aac31b0626235c46982bb067a207a0f1d44903c5154e1d38015003a09f416588cf11860fa41d38029002a00741f888f1088e0f6c03785870d4e23a40d68bfe8a630eac0db81b9119643ec47641e5856e07920f3c2c103ce45fc27844ff85760cf417b8b7e89b31b841a188ae89ab0eac1d38946897f0de4963406986a601a2079c6a701e511ee3308c86889f045c57b43bf8b6e28121b8c51d13550d062d98aea865f106cb684269894209a2196c03507610cae2039250864f1034a1843258d4a2e7a191c3cf16250c7e1a9964c863b028467d40f78dfe03da05ec02d01790c5601684d8861f107c9a0430b8bb2177217ac20119850b76b7792668517104c93a427b87a20efa135c40f2f1909a62039546847f147437d41e98066590a0d7c3a527e5058e61d92ce82c30eacbdd40fb91f203de07e81e901ee03f46a889ea81ef03c416886c102c605841d580f7065e0e6c14f82a506a60d3437e9209269e261c4c785a10d1e1a9c17d89b7116a08fa07bc1af01e20b440b1816107f60fe41f8802705e2236c07b88b50b7e17149a786d90d1e19cc11f8353051603ec48e863304b60c3c1778119066d090e4ab893c847f27bc4a889e713be261c2fa82b7040b061416e41af81fa26a4076816301e20b4407e816104d60a2c12480a106a61b041fd83f907520fc40d786dd29ea1b642df867305be1d2427d8633018651020d7c0f105a231ec0b180fd02c209ac1a9839b002a009c0d78205063a02c2102c97f0eda26020d7c279047d05960938eca82c703c4134816502d2058c013801502d602c20b2c26902c20fe41d483f102ca0a9c14f835306a20d34034837b13aa263c49c84ff0d5611ec4c389c505f65e3a0b2c16501fa258c3b6896882cb059413482d107320c84598824282cb03f40b0826b06fe09a4168816528ea24720b2c26907f60fa41f8816504b618cc2dc860b04d2059412f8389040a08920b2c1af02c909ae4f7876d13a906be134934f035d05961c4826905a255b413581650c0509ae1c482692ada090a078c0f111ad09a647a80fd03d31d9c47841d98376232a0d5c34d058a0c2c1cc416182c223e45d980fc80d30fec1fc82a9069a01a20b0c0fd02c206ac0b181e9269e09a44c286a30dba46dc2d181d9136909a607e81ab02c607a434d875502c21b748db85a31362076645a85bf03b107a64de87551375076607e81d913ba27b44c2894f13ca0adc0c2861910ea1ffc43341d98d761d54370898113b2252c4f08269056e061429881d92ace270422787ab0ffa217413d87030aa9076622e823e835706ac3aa8757139506ae4f6876113a1058607880fd13461d544ce40f186c603f487680f102c226d42e280f682c303c407e89dd02c227b40b189bd0d3e26d407b88b50b4616fc4a7934f13ca0aec12881b9130a14c40c281e1109606ac3f14163802a009c29e8c7b097e2332078c0fd02c207a40b181d901e209ac07e876f075627dc4dd89d9051e43ec34d89b11382278445a86bf089e46ec298894b269e260413481850cf21ff440187ab10ae1c042aa426b81fa1dbc35395e513ee26ec485828f063d07a60ec80fd03d209ac4fb80fd0ede52c44d883f101ee16fcae0426b82c203f20f4c0fd03d20582078c4bf01e107a60ec80fd0ede0eac1d489f712ee24c4147833f13821afc05f81e913b245d4353894b2bca45b415d81b70496242c4c5814b04d60bdc1a0837083d303f43b789b1116a252c9a782bb036e26040c287e483b3299c07e416381fa0d8c87680ff002a009c0b1853d269e02da0b1c0ff002a009cbaf40fb86be56fa07bccab28d503b607d80ed01ee03fc00a8027016e14f4057416182c227b43bc89d082c31dbc3b889ca81f74d3c076c8f501f603b434280fc81db03b407e90ed01da268407dc16303b20acc07b80ed01fa235c13886b12336009c07f83f901f60e9c00a875f0646263c25e82f501620c5478181e902c224e218ac2710d62466c194897082c703dc07f80ed01fa005401380b7015e589c25e8163132a121c4cc41e985ea07a2159c6b10de20c54395416182c204047b941638eee1dd44e540f781ee0c9445d80ed01fa058c87687750eee130c4e5416381ee0c9445d80fd02c6130c2c289ce82c723e407e832514ce03de19383251176076407e80f709861e0c2a987790ec6275207bc2b301ee0c9407681d901fa0eac1d38029002a4d3c0d681630d4e1dbc19542b381fa0c940e884d505650c9e193832501fa22ec19680f702c61dbc07681d907560e9c014801517e61a9c195c7130af90c9e19280fd065a0ace07b81630ede0aca0d7c029002a459c0d740f7917603dc19381192ad90c9e07b83251176076407e83270ed623e407e84c306561cca193c0f7064a22ec0ec80fd064e16b426187338d6246041914327864e25b22d6c0fd03b20e9c80e89f10e06401207bc0ed01fa03dc2d690ec8d0b1dac47c45ad81ee0c9445d80fd0986161476889ca8b0b1de43bb89ea86470c8c4ea875f139d0c8e3bb876513e903de19180f709ab)) (q (ReplayFast.packedGroup 6 0xd4c0e086eb0d860eac1d481e30d1a1a940f3c48311e9078e0768069052a028412488730731073e0e081c981fa01a447e88f10eb6561447a41c180d200a400a801d004e1e4c3c881c881f735bc6b8407380e603ea09ec7930f22154a07bc0f720ce59fc86840f7a1ca2f9483940f3a0ce416c2c5906a80e7134c26d857d11c101a607b807305960b0c079806911f223c40f18cea81ef03cc09e40d183460342079c07300d20814162829107f60fa4463831b27c2182c111407391f203dc3a880f300e6168c47a88cf069207040348205039e0d3c46788f905220fec1f882f105f6234c90d823d165209020e0c0f3027b01a446181e711f101ce079806900e615a40148015035a07047db407381e601a414883fb075600541d4801d07e2009c1bb820511f203dc13e824300e601bc13f86c50b3a166415082a516521cdc902868d027a3682039c37700e601a41028015003a090c03782cf04fa0a4409e8397069e073a09ec321050d01ce0348015003a090c03983a707aa01a41bb8751040a03cc1fd83ab074e0fc4b82878d17b22f8c47c88f111ea233c47e830d1ade04f437090a50f4a1a5a121c3e907e2090a13ec3a7002a007426c827c86ef150c14883a706ee49ac829437791e20ddc07988f486ef01a42db88c2850f0fec1f48611050d0c3647c88cf060a22ea13fc5af129227842db89e2848751ac2238ce481e701a407982430d4e005400e807300de17142c3424387d203cc1f88243088e1714a354243a2aa33920e0c06902c103ce1fd83e90c1603cc1788291030b088c46341619186233c0c288e881f7137c45f40f380d20a441fd83e902c21844b2080f3038213c4b8282431f8e08143ca80fa82c30fec1f4816107e20704223827f0c160e0215bc3fb002a008c00e83f1004e2ca458e862e84ff171426a4205918623c412888d6838301a41d38015003a33ac02c807307aa168c2e288f90b7e070446188cf11d2126c47682b70d3a08120e0c94b13b226044f081850d3206e4608416180d200a400a81ad0d4e0fa400e83f102c209fc223946b0b0e01ba0b0c069005200540d683e9003a0fc42e28073088e33aa034c8f900d20584463819b0935058603485ef05220dda068c3ab074e0702034c06911f203dc18683fb07d2058430580d10f320d740df829104790e06148822082c3231c148816104410c3603481bf05220584166820d0b46246c1a788f901ee1d441fd83e9002a00741bb860b0c22453c2e488f500e20e04467821f05e20c3434b86e511a50dde11088c682c305840cd88c682c323e407b806907560ddc277816121f61e62277c18311e2235c47488ed0d3243cc43187a90cf2233c0cb88c686ef01a40df82912c1201a416188f9037e0eac27783770b3913be07b83fb0052005400e83f1004e18bc3c5878d0aa50dde1008cea81eb03d41bb89ea893723a42fa88f086ef03d44f085a713b10b0e1f888f923ee03da07ac5b10b4a16ac4ed40f18dd2029624d93da80d30fc41fd80a50c6a0a3c14888f911fa232c47888ed01ee1d548c488ad10d22254aca88e901a21e643cb88f50d2216ac36793db0586233c45b8271033a1ad40b580f500d22d7a068c5c70a610296052835301e21d041bb878911f2034446b43778d86029414f83ab07520d4c078873b0d1a0ddc47c40a591f203dc052878d0f16155218ecffb045e39c2147c3ab1d61029647c80f705220fec0148015003a0fc401388d7119623c4127828f014a03440b087890c6623b4b8288e30c3641ac287907081a3232c478824f067e03dc3a883fb07560fc447a8691057a034431981c30b3a168c2e185bd0d9e52cc27f40d1857a1a4407b87512622234c17b881f06e623a440e95f5112a23b42d586ce814b0a441d388d711e2093c18e80f70d860eac00a83a9003a1ce4290868d06ee1e2427a84ef11ea22fc47080d119d6051c03888bb014a120c46e428f85220e9c46588d711e2093c18e88f901ee0a3c06888da86ef03dc1fc83e90f421aa4263428f9196235c478824f067e03dc1f8829107f60fe41f4828f09b20ddc3d081610c664c4446982f7089e3fd21bbc0f70ea20e9c3c488f50d220af41bb881d112a33a4367428f8522390c7b38f6b0b425c14147977e8b430a447b58f692c8e3d9a068c5210d860e9c00e802707aa0f5c2d0926900da13d427780d08a431484b8245a1874e5c143d085cb07a9161614d82ab0425155e2c28557137e124c4e14585920e243424389028afb0ea4a854557891612244e745558052005400e80270aa72c5c471453187f60fa41d583a709aa1a9c0cd86110af913c64b7855712d11366296970485230a4447c84d9040e13c467544ff8b4623c407b8751075623a42e685f50b42185c33144f18b4603dc478875104920fa41f8842f088e17242e585c311d223d447685f50cca199c465888304ba225446b82bd0e6913661f483a707e21364b988ce489b30eac148919911da23c40fc84d90b56169447a84d511d1136614883ab2332136412c88c689b323b447883fb074e0fc446586330c360b0602690a48523092446188f909b2079e47a88f107d20e9c1f884f10b6e22448e5829103ce0164675844705820f6a148c0f70ea20eac14881b7037214c446588ed11fa43e430b9468858313c444d9179113222142db8691058203dc3a883e907e2) (q (ReplayFast.packedGroup 6 0x6820c0c0150301168600a86008b3b00543764583802a1bda260c015098115f600a92f2819f00540674569802a1c222abc0152ee9155600a95d28aa70054be14531802a5ee2290c015273913fe00a9782834b00540d244f1802a5472277c0152351137e00a945e89b700549df44d9802a4fda26ac015224d131600a937a851b00541464403802a100a24dc01521d100ae00a802a87f70f44886425984b20fec12c8f552da6364c32c8e4487f704847aa43f9aa660f5400943f18e520eaa12ccf5f04b21ca47aa83ab882646cc47b8c7f08ba1414b7c427d843a542212ccf5504fa09644ff83ab009a08642078cc9265a150cb18865b1ec50fa6412832c8757005402683ab081e03fc10c96d30c8a196c7bd8fa9020a1c7486b8ecb2cd2024cbd643ab8fe60a2c3228e5284b33d7c12c8f510bc600d4a05866124d6364c2a1931d1ca9096601a8f5108260964a05424384864b9a15bc1f9043215b4a1a8263046e444213ecf5507560adc13e43bfa6e6013215bc41328ba23dc8d987b9104e58bcba282b684fb00547a58f45009a103c72092cd0fe63d340828ecb273a09f21d5c21f08263d447aa8f5f006a24449358f610a860ea6207912c874f5a4c97343978c9a5e2a1c0cbe926490dde11f84c886e71c748014349893a5d22050c0a124310d0e02783a508323d7448f95a3297e05840938843045216247ad880b0bae57ba050d10501410cf632c89188653441499243219f4a591c7ce831b8bc60c3a186d2cd1ed90bfe13f8dac85f3591c7ad42cf8d8a5a02161c3d711b10af60268f54856f0134723429189924bec94f8ac924d90a3e21791a2850f4e5c7af427f805a5b047ab427dac8e3d22139c73d17b109be250944284b3198432682591f52450c0a7426d8af2183212cc9111f0d093e3268f5084870374031420584da09bc3d141e78652561a0e1c1c30b7a45ca0f1c5050bde22c438e85630aea2ccc207926d2455053e38e840f235e31fc1fe88e68297196c8f24145828a053c0a581471571076608d811d182d073e207960327350736a0996ae839329ac50a82f914c5071e00a83592f0645c20e0c2c7033a58f20dfc015038e0734015418596ae452c5a94161882653a20afcb5322e62d5a09ec10126324f4207ed13b1f7d03ee328891f282a52fc05f83470fb503d6b72906d03be07747e24029860200a2078c38d0f4103b66dd91da80bb00b402e40d18826472490840a5860619fa051c03102bd028642088a280e706fc3194069853a0aa41cc40298d3a19e44528706804f42e486d906d1d6e008e117801d806a4e0a00ac01501fa008c03488d711e200743ba88f50d4a466c14a9562803b005407e802311ae23c43b188fc802b0054011806907f60eac1d483f10ea21e3c3c2813d003a16243178027057a01cc13886b10052028c47888fd1ade0d0c050837305e20294385868d0dbe1cc44568895118e03ec06840a5853a344c6be958703f65c1a051c58907560e9c2d185af01ea06742c140a19032472c40e8895027a0d0c01382bd003a01a400a87510d9e19a434a87310c322532014c07300d2008c0144073802a01a43c288fd004e00742c4813d002a01a43c28751068601cc46381c10dd223c44678d6f0b560292039c027003a1d4403988cf014222b444a85d327b5028609e8343004e00742c4801500d21e143a888f11ade234c2d5873127b619b44488865118e164431b81d880e704f41a18027003a162400a80690f1e1d4446782bd07560e9c179887b230e20742d180f510021ab42c181832b15009e00a80690f1e23d200ec01500d21e3c47a88f1003a23b4362802700e604f400a80690f0a1d441d583a911fa233c461834327b6511444c8d4f0fce231c13986f10c6e1a3446586ad02c20efa039c02700e61b1400a80690f0a0fec1d583a907e20a3c31a80a90e1e231c09e80690c6e09646a78ff480e704f400a80690f0a1d440118205118e0a3c0e088fd119e185c19e80f0805308145b788c6804f01a436286b107560ea4138870d0d19007600a80690f0a168c0e788ec802b008c46b80690052005400e802711c603b407e871d00d2028426288dd07560ea407e87190e1a028c467807305e6234c139868d0d8e1b040f388e080e701a438687190e420e9c03940a180d20fe41f483a711761324357818501fa1c84386871d0146233c17f807380e6345480780a12e0a23c432c9008814701a4386871907560ea4138868d0d8e1b042ab83f907d2028c8c140d181a223a20e0c06911a623c431b824f1195061607688e4827b008c46b40fb8d26169c36740ed8046235c3bc88f080e700a40138015003a238c03483f907560ea41f8919b0d1a23f48e980732015008e09e80690382237407683e9002a0fec1d58029004600741f88027097a238c07d81c905520a7c92a8184839304f403481c111ba1abc07680fd07320a54168919b11ea1d7447e413d90e601a207dc069002a00a400e8027027903b600a81c100d20fec1fc83ab00520ea400e83f1004e092407687870f2602a446e88e311fa23c435780730e1a1a3436294ad23a603ea076c24900d203b405081e30d5e466c0e441e3838223720e7c3ab056e16620e0c069075600a400a83a9003a009c0e080fd039e1b0c37583530486238c47881e30ee61a3435288f4848701a40e7947311c2) (ReplayFast.packedGroup 6 0x3440d08d931cb116462c881a101a2104c1d5871d0b93400c28988f68b2303443d281a108e7364c74343cb822a2b9a1e3c03901c209bc40b81151d5204cc8f641a181a2364c1e381a101a2104c01a8aed11ee5324b3085050f72198445385c9029e399a1e3c1a10826034401a8aed268a51743dc88f72cc2364c45385050cc217240a78d948343068420980d1006a2bb447b96611b2649ac33083c701a2364c2a1840f082623dc282814f07561ca4aef8ec8878f46cc22e8ec7078e145405043c7a98a089c08a80e1016655b455f41a18826034401a891081a30f1c06881a120ea0f2c917942b1be106861e583c708e616440d08fc51b8250fc19341a18342082ea4a80a083430f1c23981e90796104c0d0820b285637b2105c0332cc215ac6688649200613ac105931c8b2311cc1e385912ab637022c8c0330cd1163e20995b088e70f2c1e3922f1ffd0f2e7fb83c7878e0f2c019847287970f2c1e3945d0f6e210c01980d1082619a496e8aed11be427c85690a90a2a1284050811526ed15662c8888b0bb617e21e5c3c700660f2c239c64d28150f2e1e3803301a2104c1e5866911be436c28285150942457405043cba68a00cc91788ab26aa389a1e3cfaf1f6e03447dd83c7079619fc6df43cba87e556c0509355241a3faa1e3c64d0cde2104416884710fa210c0a98fb708260e941e585d915da514c31697232e02000437186992a060f1c239858f0ab221743d59511183502962ec864d0826013c90c822f100a1f0c3e4953f2eee1edc0a981af0ff2526c04097230dce0954aa787570d320292342c47515250c364909416834350ac6f740d1834203442098e7d1cb23a14019942b0cd2237c6c38e830a2600f41e8830d2005068606884130342396c0198aed2cc219a474d86611d2e3a7c332c23f282d068606884130816199433f803328ba1edc421866925ba2bb40d08eb71d863afc38e8a3a834300f4205938507a23b1c0d08eb88cff48bc7db46658cfe00cc9a2945d0f72502c45386590cc217243328acf1b2919fea158d828cd3104c1a144338caa10ca30dc2db1a550f2e209830f805a2bb2068c0d1061e3eda193d20d01410c3e209945d0f6a1edc882884327ce046cb239039102e4b7482240d1864e48bc1e580d11f7e591c33440d1ac8e0344050830f2c0a210c42087b7220a51749e88fd51db2103c290430f8826187c7e940d1861e1284215851f01a2472433087b528ba186c7ea430fac8e3f4c84e80330bc6502c330830e87970c9c917964707963efc334d05100660cf21e5c327245e19fa044c42b009e4414416808927ce08a408d863307964a02193c3270d0a00cca2e871f2c8e19a2342cdc1196632c48a943278d0a0c9c34793450066591c348c33d1bf91a3e21783d71faa591c46c84ff1fa50c9e3479345064e377a347d42b064e372a342c659281a17846df43278bc60c9c5868729043d19fe32c85e11f5d19e6a2e8fae8cdb104c65e4669867a37aa1bbd3d11dc904c628e837681f351f428f813101f20324bca4667a5d2448a332cd910ad6363a31bd62f203918be6e692811b91186e18d8fd88c3348c4b2f4381809e0e02301d6471df5180627f90508beb39b477297972031177607096c72bb909ce21582728ba71624adc45c99d0e36448918e62861f406418790208b8f591c80c44ab885612aa13dd385044609ea257c21d2c4111563618093095e486c8b6964b08aa5cf20cac01b00a606540d345bd88ea40622dbc0312a7512ae25585eb080516c615782a90272475a2d7c5e3263516b607d900306da3fd22d3c52f0b4e400c7fa851906da29ca2d3c0fb2ecd082e2b5820a8b2b1d64557420ba8520a74156820b286d12a61108b8285ff08f431842f981264f6426d42db885652bc8e942bb80224ff2143d3e3203109662ca8cf281f70da492b40ef885652b4254840281d7197cb3140a19eae03bc050824904b20bfc01e85ad03f23d742d38e43050e568c423883d10861edc027865102c2163448f9415017e1afc2389463068e046c30b8235191a0be407d87eb0fe2591c21584a1102e1b3440887d109f6140c7b18ae90256141439687430e8a03aca54877b0efe0bbc16d82bb16990a1e12c80a101de16b414385a68b5b03bc2d385b10b5a16dc2d78f408b6f3edc0199647067a3e722d8c0ef0b4e390c2d88033067a0be22d8c5e30826591c7a4842b0636204c6518f4e8b5f31347af45ad9c82393c6268e508b4f390c7ae92cd1ec10d0e28388de867b10ac209807f11be1ed428297a086430f44103803d0ae609fea9380ab035903be12c922f05fd02867a880a104b2104c13f8321067a169c32c84370f7e21048828e4327ce046c8f18ecb01de0d0a2d3d3231ebd0cf64438dac8643028412c85a70b5a104cbb88321281600cc6458e411e964afc23594150ac615d43df847124da03fc9cc4321867a197c33083211c9d169e12c827f0b4e19649178d81120a36aa2d3c25904fe4d546dc83d1007a169a2d6c659281600cc7a045a7814209642098f4b0066502c46f86610a0e3e9c7cf830d8816068611f83ba8143096413f8f51034219647b0954b0b4e48bc0508e4e834306842098f610c9a552c2d385ad270a0c3472745ad8c9a104c1868e508b4f19342098d81061b08bcbbb8436834336bc7b78e451ee24e141864015802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c20784d501851a561d5871d07e200d420986951fea400c32d828b28f6041c082845d01421a5eafc8ee08d2b104c075469381c259d2348d323015919a63948b088cc7103cb01463981922b4a31bc46d278918be10b8119122e0a14769965a8c3711ac523939a8bc354cc08c828527a9174e3a8852e8b5f0e7446a41a58e52046410e8285066e0ce41a682ee8187178c207807b094e043c8f1809308064f6409f80cb0186336cb3a8015034a16469ee963e8b1f087430940f9ab5e486c07c458d87ba2a1229ec09508ca04548f74503a54a010ca7596b125b10c862458a8680f3578c1e8801b064201e218dc0ad085e5d3a186c463262d004600894e0846b06fc58e420b8cb647820ecc3c30ba6139a095cae9254503e6215850307fa18e2068c81704de046c23891ad27cd02b6056941101a102feb1b810b01f102b629e830d017e04ac2f180ad08263ed4215831b1026328c7de412b815a163c06840bf815a3ee4186853d015a0344966820b0b2216bc3db804f0492194448f946302c20d1c2c682350fe21f440ec80d1061a1944a0a8471009e518c48f8347017e046c29e92cd041602b4050812b250218bca54900b071242aa2d7c0ad01a21f0c417884327ce536cb9a9605023611c47f592810141164605680d1061a163e9668fba8a7b591c186433d88261f0c41788432f61082e186820b015a3eac06894a3108244149f3811b0cbe50542389647259a013c0568413081e3eec19e85212502198c76a44dd820a402a105c0ad1f56104c06880ad061a4b34b2394a310861edc420910527ce046c105865f282a11c419e811b25020764050433d815a3ed2105c65f1fde3fb4b6d84a11fae1efc07f92c5241a082c76f430d815a395a105d493014102b60689411015a082c068830d09ba591c01984132816237c19e865b03c640fa26ec30d0066104ca0588df0cb639ec0f1c40d03c616ba186c5e10c8a196c26e9647189a22c4019841311be412481e8cf5061913762f0865b0c8a313445880330826237c3348c751d920c3475d420b841602b401980d1189a178432d861b0b22377c2c780d1189a00cc458841300fe237c19e87b50a0a4414416910f27ce1344a6d8229023613742c490e11ada14f431845918b22034230dc0d10c8a00cc6268e271d8a591c86f920d01424e8c9e68f3c8b23313473b420b882603442c88c4d200102b601980d1041618dc32d86910d264dc401980ad0b1f163c05040ad8b4610bc1ea80330826517446f87b70a0a210c5b4861b015a49e494a80ff097d02b67028dfd0e3a02b2349c64526e6407a348c0d10c6e196c322820b08261644019937328121a4a31bc20b01a2228c4218841104a20b4b1786370bc639b495d88130856406231bc8a310862094b17901f1146210c412962f259a39b2105c03301a2313420985910c6e1914348807f08261ed43dc87b7105a209c421962f086a3a6c28292bb041518de62688a31086209431b4693a006415c2078b690e3a28ec8284691a0ee27fc854420b84164272347ced928723f4a33fc5750ac65a0a337c5430659198ea0e80a08c5b178c664961f20251646019865f2cc1082e21597a083431d6c54540d18342013406841a1841650fc0d08fb7041616449178dbe8b23104c28a84351cb6210488293e727a2046c8f18ed884170684050820b0b22591c9068fb4840b00b402783a50f6a1edc41682052a261af405e45918342395a105c1a11f5d07a608a84bf062d06ee2be813e8343082c0f485ef00660344124841300fe237cb3087b50f6e441441681a12a1e134488793e703760d1c2898663110208963f48234834300cc20988df044a07a40d0859101a1176e76186491d81164612480a90a0e144c6348eb71d860c360f1830c844b068480d41e9834207a4068942b0066104c03f88df2cc21ed4882882d1cea4f9ca6d8d9d09ba0894712833d1c350896019841311be01fc3da910527ce20b4a6d84dd09a2162408d910f045259846ce8505049202a4112833d0c6243646b5865521ba14f696b92d125bd089690690da83d300cc851945d03d21ed48529105105a3a6420988df27ce0cf4a6d84dd213506860688033034208942c8942b270a104c03f88df2cc21ed42829105105a367429e93e729b613742ed833d0a2638822edc5131c51164606881a1285600cc209807f11be59843da8d9d220a20b488793e729b608a426e859122a2144c856833d2141164620988df00fe1ed488293e7105a536c26e96611b3a1a447014225834216440688249015200cc209807f11be59842ed942b0f6a14146ce9105105a443c9f394db04521374112833d1c3a30fc7478e2105230e54368840b08d6045414845918342176ca1585908bb70344103803300fe1ed4882910f045239aa2c8c03308263804a2e81e911be1ed47019105105a0cf49f394db09ba37f20fac2490152081c01e96ef03e914f62b5824901520e54275931d299e50a20d0c0d10342092405480331cda50ac2b593850826305446f86690a2636341868d94844b483470f41a181a250ac6c282490152081c0d0840b007a0f44af1915f077601e4b7781f500aa4a4c2b7855f05ba099c936853d089e08920d0c2070bc2092405480331d36068432a928b0cd23a7c74b839522a209bcb51881704721b4cb1c41a19d3a07a474d40d18b22) (ReplayFast.packedGroup 6 0xcf40278013017e0dcc829891f014a0584a6f811b023a03fc00c9051095a3bd21b9c013017e104cb6d8ffe867b004c05f841305173a14b6d8e7c82c3004c05f84132db633f40608cd1015a00ec052810124ca3bd2052c0bf082619443df4013817e17bc056803b02c2080400980e1067a02941e8857300ea0aec918827f0445029605f8413014a013c32c96d306e60a2cb2388a31082441441693e7078a046c23891e306ee041478892811e2d0dde83e928120150dce05680e12cea407c45185f52b76210219ec0bf0bde02b40b082010076004c070833d07a201d42b992312d16335213fc2850226529a009c0ad02c2080401d837306ee0f442b995fd002609fa1bbc0bf0cb20284b699605108244141bb43aba3c63c0a1b9c0ad02c2221c19e4161817e1964b6980ad051603fc0b0837906e6406c952840b257e11ac2a185671146210c0a985ff0dfe133c676926c86e702fc1b980a5051603fc0b083790cb202b4ad1884302a60eac952840b257e11ac2a185670bf217fc2eb86ff099e139493694ad19e90eae1b980bf0cb2247c08d95a3108e1fe442187b702c20a2c07f96d323c60eac80294a91dc90eae8f180e1017e1964b6980ad085e0a14a5383d50576074412b83632aee17d21b9c28b01fe058407080ad00760cf495f846b016602c40ce80192491058614580bf0cb25b4c05081070202058480683ab2035058605f865905160dcc050804f2f02029408081072b46247ca5f81611086211c08d8147045216240a987f904ae16a42fc85d707e2402caf791e31e150fc605f86592b46210c0a9828b06e6013c0b088470ff2028448f814704ae16a42ff86ff2f020294080977101fe02b41f892a508d6291c48b81c51dd631f46778ef087e3210488280bf0cb25b4c1bb4373817e02840839771067a0dcc7488101020e03fc32c80ad2b46210c0a992a508164afc23585430ace17fc37f84cf2dfa32049364373867a0284080977101fe0dcc1d5ca471dd90dce05f8659015a568c4218153254a102c95f846b148e150c2b385ff0dfe31f493684ce867b02fc32c8372851719b405fc0ad051602fc1d5869b075602fc145833d07a2586c34a43ab8516172405fc28b015a02fc44383ab08e6415205fc28b017e0eac74392cd20e50cf614580bf067a41021d5c28b017e301c73b428b85160fc421780ad2c2e07e49918d7b0142086405f83ab01fe041c08083f9009a41ea1fcc0ad2646516c96688431d1638bc4af882a87570a2c0569617264602fc19e804d07550fc60569323085e0fe21d5c0bf067a406a145c69107e23fd40569323017e3fdc209803507560a2c38e8105020e400c05086490d2d0fc634880ad264622c41f8821d023233f419d4691817e1934056932329de2104882921906e75b4c736428b85160eac326864906e50cf6a2c945b0002504a05fc0ad017e0cf44ff8691203a1a6e0fc936f08d602842f08107201d1a4605f833d015a07e4348936f0d2b0284b288e768bc3085c2f04691817e0cf42e4c9ff20390cf60569323015a07e4217833d01fe1724b0b8d7b0142041c080869107f241f2348c3f10756257c785462d9af602822e4c0ad043207e421785e32c2e103cab4932d0a8635ec05084d5020e040459a8f030c5a196cb18433d815a0cf4b0b85c90d210fe6b0b821903f20fe2348ce9d1d820a2c1d5865b0e3a3b222e4c7f3203d0cf6056821903f210bcb0b840f19924cb42a1833d0fe635ec050901b0fe6013c21794df203213fcabe83d51366463c4a1433da6da39b205fc0bf0d22411c19e85c9017e1a4434a900f020a041c0509793241a591c799469588d602b4523967d01c202840808eee867b02fc34890010b9202fc34880ad0826221c04087bf0f6e197c330833d21ce034486c45c9817e1a4480080bf0d2202b420988870b92403c34a8105020e0284bc98e3a8d2b1efc32f8ebe8b9302b42e4846b148e59f407080a1020238ea2e4c0ad110e171e952846b0232245cb3e858729ea283a1fdc57304020a14a7883fa8b7b5a44a13964a8a7b044c38b828501c25aca05fc5c9203a172405680bf1162103c2b686950b7a415c67e85e32566182c38887230d1a013c056803b0b8e14f405045bd8d2a407c056856d081e08042f192b3286e182c388872324da1a34056856d081e19a456785e3009e1a6c07f869d014216f4a6b850508ca13222dec413108220b404485bd29b51a760a194df020e03ec1ce900b11aa13fa34ace7d015a104c74e82010d2a15b420785e325662b3ca1b860b0e221c8c7458e9f0d1a19843df81051c6211940e745c99b2639dc05f88b11b260eac38e84130b920eac38e869d2da61984764469d87561c8c056856d0402104c959943724da23dc8d9850508ba5a9c57c80a08d37104c81086610f7d1a562b684ae817f1a5480e869520361a5445880bf1fed180620988a30f7e210408291052e2a3bd22e3c0c129be180205fc65f29462104882882d017e50549f384710236407c1bb80a12502171a1bbd3e70236478c1bb40bf815a104c34d80a10d3a104cb3087bf00023a2c082935b1c6202fc74b469d815a1ca408b821d01c20a1462394a7067202441bd8c592d251a6e34d8f7920091a6e80f821d12291a6620794608d2b364c34a4697a8f6117434b46959cee1a5474283ab0e3a3b0c33096d289ab)) (q (ReplayFast.packedGroup 6 0x29ca2b0c01327c6424226ac0131d2a3ab498b857908ea142cad38acf0a5e2a42256c05f07e2004c80b85e3081e137c98b8579047e163c07c85ae87e3004c7ac801309aa0fc47f184ad1cbd0fc626a805f01da004c01983f10ac2013c2729799274d15869e68e9487e3004c2b084330f861edc041810107e1158675693b11c6913560f9805f081e004c2f184df001e231410f87291476405c57488f32062004c365903687573abc3658eb483e7017c0768013270a405a02fc40f0026178c1d681f30ac20f541d588d909be1354a648f9500be392a26ac5e3081e0eb41ea88d909be004c2fa84d50276287c08f81231c6917d601a80131d5a4e8c26a8f268ac307cc01a83fb01da103c00985e3075615b41008acf0b1e03e41ce8a7511aa28c426f824d0a5e4e0c5398e4b0a163ab21d5c03500263d1c72f93a327c60eac76e41f3a8ba1ee441380350762150c0c1840f0bc607cc8964205881e178c26f88c503e7282c10f41d5807a038408a8ea908d64afc23c867e81db004c2f181d51bd201241028f69018207cc827840f09be41940769067254e3f0c26a8ef929f20404b2a4205802607546f4840f03e608148274377aafa26ca102c013299246cc3da845d105a4304adb906483e703b4207801303aa37a42f1929b1f86083c05f85610f5a20b41ee95b712860dda076c01303aa37a40169355209e0814076945d23661ee474088a703e5081600981d51bd2168c740841f040a53221bbc4df20c907560ea801306ee44946ec41d5802607546ec45f1852e51420eac37703aa004c919903083ab01242f786170b4607521bbd75706ed0bd636282af05521b0466382f50d71178693485f08b8f3dfc9d390908793024c084936483ab53249a18c5523661ed43dc81d50d3e20b445393350792532a077c4ab01dd15ce9fa93248ae300cc9d145618026419c9ca8de88aa71ed441694db08ea40ba272c013205d12b69f18f4688e7103494c85630082178c21594ad17b21d0ca1383dd163d10d69ae8433809e004c9d393d11e4d104e026909287f7004c7fd43f980263a54af58e5e87e34f8c79343ab8a423f8a1b9c37306ef004c80b437380264dcc7d943378836485a18dc01320610b8e46088ef04a22352158c07b012600aa13dc78528a10586bbd863281f340242d696bd1ed102fe6ec96e520ce07747e14079854a45cc4cf401380f2004c18d407980f200b438f91db00f102b63db94c880f301e46c980131b0902960e8934880f33754009c0a5017e02b403c8012817f004c05f812101f20284070816101fe09ec93f9647056234ec0f490a0856302b405f8013024203e4050936100320584158810504f6104cb848841220a4f9c08d948d1dc90ac613d80ad01f20284070801326c2006413f80bf0242345cb2381e92015058613d80a5002603e405080ad26c2092405380bf0242104c04087bf0f6a1954882910f0452454496d8d3b252503e605f8013024203e40b0810702023a2c6508f0282c303e405f80130242104c0b09605108651fc3db811b023a477c1d5416181f202fc009812108265d6c74540f9814a004c12480a7017e048405681f9042e35a414285610ae254c407c80ff25522e1c06e891719b20576769868d05620b8c19b40f9815a004c0fc82172a6600940528d690ac20a1412480a7017e04842098119122e4aa406980f902ba5814a3f811b023a45a4772415d98b218bc74f40f98866146442487d902ba0d8c66c8ed306710296056801303f20584052837301f20ddc07f803b02862cd403d8093257e11ac93b968d016202dc032855281f3029407f8161015a004c0fc80bf2b46210441683f1123e134408d858901f2028407095dd00ee4b841da95c7164903e605f95a3108220b41f884d10b121944a5f8229282a11c448f92cd009e0dcc052810701f10fc61b980a502c2004c05681f906ee041c0808e2f078b102c235939a814b004c12480a7015a07e405f8413078a02941f880a101c24d8404087bf0f6a1edc32a91051086443c9f384350452046c282826525be35fc94943f1aca20f1207cc11b2f020474805901101f23b8a1e2c161002602b40fc841306e60294748975b06ef4dbc050437382c202b400981f9067b11ac2f0428b842e5a920b0c013015a07e4217862d04f602fc009812102c202fc0098121015a07e42f782171ad254cc80d817d123e456c08e964b1dc909ee05f8013024239b20b0d6b523be1edc42195a32035004e009816104f602b2009c28b0026364c7fb428b802639a213dc3d10ae6549c10083fb04f653c405595fc82c3004c7ff833d0516058400980bf08261944b6d83731fea0414300920d2f26180a1b9c28b017e1944a0a8471259a247c20996db067a03fc0b080e1002602b41429675016611ac08d8cff2502415a19ec28b02c2004c05f87f301021edc42195a320a64834b23906c8517058400980bf08260cf47fa8373020a0a2c1bb97931df90dde1b98161082602fc009833d1fea041414586512b4659844208001105a0f14906979308ea3bea1b9c0bf002602043db88432b463a1219ec16101c2004c05f80ad08260a1408980b308d60a2a0b0c01301420cf40b08ff4867b104cbad416181420584009833d0202291c770433d815a02842e38161802602fc19e81611fea477c08387b70fe6210cad1905282c3) (q (ReplayFast.packedGroup 6 0x17c2399088830f00bc75185712171018603091db0f72209cb16804c81eb282c8ed87b9104e0efa030c0f901ea4dcc03040f5875a13fc1ef88d880c303d4017906d28ba018499e87bd18aa46cc06980070ff21f842a1845d030e2b3c13c90dd0cc2534412b836b20151136226933a8b4f011c0168c552ef24cea2b9ca990ece2a6a2b8c1dd29551586023913281d710540754553a09a4e1482f44ad8faa1f4c3e7910524150ac6a839478843f00e415840f981f20e9a102c5190a1e42fa07cc05f01f212b49c285e3043e587c2a98e932de20814751455380be154c050421f81f2158410f88c50142178c207935f09fe0e742d3456180be03e425693850b4615840268e928ac3017c05093850aa71064b5390148a430e745a044e586d259ba256c05f204603e4272805f1f62017c05085211cfe3a9428a84ac8a43106430f80a089cb215402f902300be139407c80a12bb600cc72e8fcb1db6538c081808089cb215407c805f09ca3f6c80490b11f16041caf593cd2109139607c80a100be139472e8f771f95139607c80a100be4f342728e8d1d4a3a4c08395ea89cb024c20c803311be103c253810f0a0a32a226ac03929225a1a0dac54d2c3206d2256d52328b910d601a8cf10867197c60043f98cb62c0207cc05f01f20fe480a840f0bc6282c20794c90f72209c10f866f22590efe1d885432bbd03e61fc805f049202a41df85a30866178c20780f90b460e040268fcf15fe421a1dfc05f20460fe402f8fb1077e00cc03f87b71086017c1ea88d916d213fc8434433809a42121fcc05f07f2408c9c28433197e340462e8d4d0066197c67844338bde22c40f943f98bc6587c10143f1a2e618c21d3c05f20450e0620a84191d4506560fc803b032a4a1206dc03f050a044c06d91c0825b0454070803b094e024c09693d92d1a0e9a1bbd4391c690dce3389486863758ec03c874b17b1080e07092bf08d604549b781c101650236070803902125d2c1e482c5040605b4046826485eb4a2404c802a858f569c23c84a3099d07ce90681d4838f103c08a860b1d524ce207cc207251610ac26f94ad002e003c0108b9700de037c88194412459030e01c972080bf017c2f1961f0186004c73840c38026402402f80f9272e030c0e3840f265a14842a18ecf26da405a0e3c05f0bc6004c9cb840f058e4cb44118543065a405a061c0132012017c07c939703e6030c0e341f38026402402f9397081e4cb45bd854303e6129c085892483e7004c18d832d26da208c082882d25763c9a0e3c013038e3b3c3e187b728f2405a07cc05f0bc6587c07c41c7a7ce03b400984331f29059628893b481f303e4009805f02ca07cc0e38e5f1d5e00cc1fc80830f72229c9ca93cd1b1507ce25380ff1aee4f0c9ec81cf05d211acb1d41c78026071c3d387b501064b0401993cd1b8d071e0098c1905e905960b280132012071c7258e5f020e00cc04187b9114e07cc9c281b11b1507ce00985a303e6017a0e3c16501f2004c80481c7020e4d548f18f7f02364ffca6441c7a6aa013c2d18165081e03e42f1807b09be004c02f81c70f6a441402685c682cb03e4253805f021605946bb93c32f264f64b1d82e882cb03e40b287b52f265324009945d1fa105962d1840f0bc601ec26f805f002620b40b28ead03e656dc9c28d8a838f4d5417a4165809e129c085937700f6178c20784030822441441693e7221e046c11496eb038e4c5207cc0132012059476e80330bc603e47678ecb01061ed471a9105086903e600981650bc603e471a82c70f6a53249068f0e82cb05942f1842b002640240828e7110261ed404180331f650bd6a64808300663f42163c41f01110596009900901f23b3c0098e71002605947f185711f2903e6009805f01f20b1c76e8f271e5238d4b9287b50f5a53249ca83f11b310b1e12480a9002640241638c631d5e04141fc81d523450b1e0099009020a059481740f980be004c2d1935503e603e460e8f0e83e7013474a40f980be168c00990090026041407c816587021f34001930681f3013484840498092199a076c12302c9017e00980ed07f6017c07c81f3058e129cbb2810b025a4ddc23f82f506ee0eac756847506e60f545e68add269e45348a48cd486ef4c8c009837707aa4244849909908ea19745e542f5894e060c20785e3256615b430582f50b1e1c8c388973327b90b1e00982c71ce10dce98b85792b4e2b3cae383ab15290b1e07c81f3058e4c8c18dc0132122121c78742c781f20dda0f9c0f900be03b400982c703e60c6c74a8c6318c2075218dc0ed00be03e416384ad06365e4c1b944ad81f203b402f82c709ca07cc00983f1090f013c2b943f1822a0de47878c8503a907ce00983ad03e50b1e0099385202e178c009840f006a53243da87b9105a209c1bb8ead083611d48d98a0b07620f0c22e854301c204542c480b3159e182c358934f22d60b1c2e743778026154ca6441f386e640c2042c40f010a182a07cc05f01da103c00985e30856137c09a96370a3e03e410f81f306ee4c8c80b43778942004c1d694c907aa1ed47f2837723920eaa0f9c021001e178c443856d04022b3c0d6934f1662266c84c88eb1d6903e62f1840f118a137a02fc0131eb212b402f83f103e6004c2f184d50ac24c5c2bc95a7159e163cae3852f01f20e7453b8a71090e) (ReplayFast.packedGroup 6 0xfc40ca41eb83860974318419f846a07ac0cf805f00c2103c27f932d04a255f41ea899113661dd44d741eb8bde017c077807303d645bc0cf80610bc60bd498b8711097212f481685c70d86140c315899b28dd0bd60cf8061081e4cb42f7805f01de01cc39481eb06aa03ac34a83810a0a0bd21c0c0eb032e45bc30185c70d5645c434f8afc86ab067c1d442f58d3a1a7c1b58a7483d708d40f54239807622248cb94f105ae01ba11ac19f257d07ae11c81eb033e018402f86b9046a08740758695046e16ac34f836b17762ef42da8b4e846f42c485c908907024cc211ac03b0bc64c3c307934924620fbc11b823502c108e62f7805f01de55fc03941eba86601820cfc5e30bde017c07780730c0a01842b28577033e181c2fc419f83d6070c030819d0bde017c07780730472067c30385790a8610d4388845505ea0d540c3869486ab45c41aa863088ab49ac68d42f58bc6514417a83f717b10bd617a952a83d717bc02f80ef00e6067c03085e303d6136403c83f70e52181c2bb85790a8611542b48a3d200616ae355869c89b3017c2f780ef00e601840cf81eb0af2150ca288455860249ac84742ffa2e60bfa21ac05f0bde03bc3948072847317bc02f80ef00e6067c11c8a0d038651444f98630847301842f7805f01de01cc0cf81eb0af20f6411c9451054a057c813423987b22e5418090c483d7465c2dc8299052e514417f419f8bde017c077807300c2181c2bc81eb03f2098411c83d5033d0fc668d8d431a8a327c01a9658833f07e42bc819e83d701840f585ef00be03bc039916f0af219b41ec81c3069b2a1454385ab150507ae02f80610af20f642f780ef00e6181c0f540ef916234fa039c0610bc601cc21580ef0cfe1cf43508bd9069a0bca1c1d4f101cd0d3610c860c81df01cc077873d0a3a1e72198c5e3066103be2f180ef0663103c3054251a16e43147558435211d03be030857907aa03ba0f5c2610472067e8a4815f0cd9063e0508f8a81df01cc21585e3295a03bc030805f0aca15dc0cd819f031e45d40ce8bd900f251843a183ef0d2207ac2be825108aa0cc2128d21b16da15ac80940ef80c2017c077860d04320942077c0610aee15949a3807300be178c1a682190c121a6c17180ee869b4524030934700be1a4433682610472057a039c67f00e62b3a182d6e1278d0b560fe928909b10b361c088f683e30a941a9834f07e101ce03085790d62086410e80730346066c02f869503e20b341ea80771512298490282fb069a29a2166c67f00c21ac40398579033607c41ea805f059a2f5c6a642cd87260e0c030803b2512597a0f8c05f0d62018410c821d0af21a540d181830bde07c490d83d500510496092845a80e70184358821d043219fc02f85e3060a496450681970c160f9c20682cd00e61a5416a86b50f310c1603086b10432178c182860b081a0f6402f8a33150a2a0434b85b32162382c6c48ea4860b0184358821d0432017c2a1857903461a541ec8a331512298434b830526d91ae61ec8251950229bc5198a850b66094482f46b5a43607c217ac03b03fa063c17a969286630bbc19846b1999219fa355d05b0a1a417233fc061264619fc02f902d0d361a7cb4c46a391120f5456e914d19a91a7e32e866121610bf65df8b0f05fa2eaa34ed05b2df6413230cc011294d07b601d861880c700ec155829903da54c403192e688e70f54239469ba0b6417c82684351cfd03ae85b908f218a42fc07590028d2f37e484481df20991a5683f9009201641e40758ff480532a245308a8b14de1b843ac80288d232a245438a850ece42dc862865f200519fe030840f16f506560308219272e06520e5cb6d164606745c082610396057a336c04d2111199e4dc89e909222422319d4c90102041478c462f92b224ec12589528c5b28641ce81350731187e35082f28c0729cc54d8775153103b60768e971f02047478840ed81da391c08f8e3081bf037c0319531220518060708c468bf32314077456b8ad617e43b78775156117e653b876714f117d64448add0351171e91f92e519ee1ddc55945af9112470c0d4459594e62a643b18a9e8b0b1dcc3b08ab28ae715cc54e457194ea165455642cd941a0b340394301860215c43ba8763156515c6555875f155d15ae5568aab0ed629d222bca8508ae2a0227bc7550eda2ee20bbc16f2f4a05da239ca89150e1d4c545444d95822e642458b8e877f40247fa901329fa41ea1d3ca850ec62a2a180ca7514ee1d6c53d42f7ac72564427b8b2885e72ca411e863484272e9c5d482f3175d07c652f81f105ee0c0452e40738b0a084c87f807285a72f0c55a425987be29120f1c3d71551018603083a6830f28fc52082f3148503e63dc88a72955018607c805f00c237140c385a303c64d547e741e39cba011c20c802d009a3f048ed933b2cc21ed412682d2830f017c03080f91b8a061c7e78fb7005a476c3db88431cba33c4a6b865b03c63f820c3c05f00c203e46e28fb70b4e397207ac123020e0592030c0f900c2017c6eb4061830e017c03080f50bde22c42f183bf085613fca56800f00424054586856b0e461c44a75825925b10efe9aa908681eb168c017840f0bc6013407a406180c2061e20a802f06850186030802f081e17bc45880f900be476c3dc88a7030e0efc0ee844d2956150c94c8e92877f)))) (q (q (ReplayFast.packedGroup 6 0x3aa404a8465165e02da04dc219013615b40fd8b51286e5d84a1a8115007e2cbc754409b843200a4010840f0e464c8c12c809b0b5e183c2f281ed1252092c87a83df0699026e014803f2646096410c802101360c940b0892907be2e54afa834c813700a404d87292646096480982190042072c49481850382061a0c2c2192a5a4c8c010826107be061212cc27d0432008401f825902c30dfc0fc81612be2098a13ec029043200848c981cb0601026e394871122c6218408584a70552026a0f6c1f903d9092e5528b2482c30dfc1c78160839745bc25d919682d3196c32482c0805300a42b692bf033a0084014856d081e182c37985e707fa563413e8168833f19840e5416b87f63fe20b4c19f15ca05a422e816b0496198432591b3212d092e5568aaf0ea61d5c555868b153105ae7fa824b02d619248d9904e82d72ab4557816b0ea64d3c555424ba366415a0cfc2410ad6092c02b85cb033d092e2b88ffb0c92415cb7890708397192c81a41bf94b208bc73d4073a012004c8034057945e015c5c581be80af29d41258a588053103c02b8021005215e498b807308c64a94306860b26ce0864379806905a633e2014c029081e015c0e58069042605a459f8021033a1be42394213881e0ff425284a32a56182a0b4c4c702d2133a0e5c0210052086430685770e0a0f54a9e834d01dd00a6014819c838f0c548ed419da05a004c81b4029833a015c014840f00420b4c16486f30c16066c2a1874d052e4f843a386f52622206c08a84cd0a0a071c0e5812502be49ac84941cb84260bf20e3d0091fea21b41df86cb177a2d9c1258ba28053060c01085ef111202648a48028833b103c02b8021043254b430682c90c2215e42bb83d9033a404c36a81c7039624a20e3c5e705d20d5c8f182ec833b08dc16940e790b6039a0b5ca6b155a0bec531416183f2037c973415f8c86197483541258cc210cc324907480531a8c1ec802881df19b4009841281331d343a382970ce61b5a039d5c7262d017e1f3938680af0874b3480570cf61b04361840f022e133402f81a502d659d202fc21d0c1a15e41ea80212a7a0ce4169819d16ae431486e90d52c8e3b0a02bc21d00ae017c1bd80df00e65a4c048827e80e7017c1c3821d00ae0dec944860d007615e4b2f405f843a183402f819d0bf5018608980e12551017e10e860100af18342bc8258804317bc02f80ef00c201cc95985e3024a026403980610ada178c2078669263a4bfc1ce8057026a13fc1cc800f0042286202bc5ef00be03bc2f1807300c215b4207860b0e461c4495992ff0c1e03ac346866901324c7450b82990c3e0fdc0af820116c60a9c02b80950935057e2f1806100e615b4207860f25fe026498e860b0532187c1fb85ef00be03bc3918711256603ac346926d0cd2057c01d816108ba071c1cc8b31053653c4008847f0609057e03980610ada178c207860b013256140af42c385861614555875d155d0b0e54f8a9b0eb62a620d0ca8503422a1a14cc35328a109761f99670830b168c0c24251883a188a0f5d64f03d508de8a485f4846b1dbc27b41f587a207d2102c9ad00e507c630b8a3483df103c50541eb82320cea0f1c6bd061506b6152859e83330e5457d418b8c9618a20b0d1b3202902660308073256617bc02f80ef0bc60264092d397262e2c3435784630e221a34075c2ad03c502660308073256615b42f7805f01de178c075803b040250dc2078acf0c161c8c388926d0d1a058427f8021035a4d3c2e78597024a1d1480a91b308ba026490f412580c201cc2b680eb02c213fc5678201007600840d6934f2c2e0c04092416180be018403980eb0bc615b45678201286e4acc0b085cf0b2e17bc077840f0c161c8c388868d24da00ec80a91b308ba071c3a581990315071e153847f2699062e18090b71f2608140c54199881e182c39185ef01de440c0e3416180c201cc2b685e3081e182c567961702c217c49c6418ba16e0b3484741618d4a08049a786d9230a0a6414b8cd5047a16fc31840eb81d60b0c27f412585c6400a075c06100e6017c2b685e301d6103c567860b205a0c04a2882a7054a015c0308073256617bc02f80ef0ada178c207860b0e461c44361868d225a05840cc818b159e514415383d708fe1734315933f003e266c25e812483c70aa411e82ce82c30184039815f8ada523a075c06100e603ac2b685e302be07fc0f785c102c20f9c9c6860a82bf018402f807301d6057c36092b30ada17bc07783d70ba2165c0f886a5159e1c44936938d269e1a3414d8297002211fca288861047a116c25e81eb03c6404a0f8c07300c215b419841eb8b2a1004355836b145e29d40dfc24d14a9067e1d38a6e832b15f40a0415f80c201cc2b685e30b1d026604c847681d70184a1a80738bde017c07780730e3a018499185ef00be03bc0398729081e067c03080eb09fe003c010815f265a18b20afc4ff0bde017c07780730c0e0f544ae40eb8bde017c0778073033e103c030815f265a0c9407583d508ae08da0afc5ef00be03bc0398711033e0b7c39481f102be285c17f415f8bde017c07780730e22067c16f85e317b20fdc030803f064a07ac0af8d7b0329057e2f780ef07b219b45eb815f16ae54ac04a81be832b01840fc803b0432067c2f7805f01de01cc2a181f128a21fb40d393f10c62) (ReplayFast.packedGroup 6 0x9f6ad991da84db11d4750425988ea3f6a125c221089908e623f829b256108d623a8221171d07b61108b4a83af0474b3d41d388da11942c141cda05e004c85f41b9831640ba025c6410bb208bc2128877175a44a48f992191816553c31281b92a4a012c1a5930c839714ac58341718f9605c20bcc03502f201fa0e0c0e104fd06d610c826c833f09241088219254a067a0c2c72f0309067e2068579061a4faa0c2c509013105a62bc963c81331d445fc86f923260262094c6f90ad5026604c8af2813704a48178021025205a481e818501365aba0c2c129203105a60178169025200847d08f6b033e3e020b4c129205e04a40da802102d21d4401781c12016061428c836d03ae402a0c2c36d0a32427cb5788490fb206120dac169025200bc0108fa11f0200d420b86491a9235da0b4c129005e00840b481b52016072c81e8107006a07320e5c36d0a32427cb5788490fb203b4b3741b5804204a40178169043606d40e98649082e14640e541d3843635c40f541b59a5607aa0b4cfa11f023b2c20b86490a2600d40e584dd2c8904a60e98169036a1444094802f046a1cbc0f6824b0ea216b41ce84a70ba6008411c424b8ba63fc20f6c129005e06d40b481d3046a10843978ffb03da3ba211ccbb90de6464c0424235804241ac0ff8f2d06de14443a894c90f761f5c0e08185201107feb3c917b29f107b62889679093a047cafd87d283af00d408380830f761f5c0c2d6b92cdd05a609481b503a600bc0b49009039239c20b4c751004214440c2872f0a5e103c3a8821b05921ca4b34966502d2131c5fe86b30ece08d41c28bfa830b086c0c241698ea205a45fc83632326206c5798b5d04c1074e0949016836b00bc0948f5882cb1bcc3a386f5080504a601781290cc205920d0c913080505963a8852f036904a60d0812902c9072e10d80350872591442180ff104a074a0b2c02f0342072c397850d0ea200840b28e7d1eca2a64091961282cb1054286802f0042075c7aa84391082212440687d903da3a2c08381650236478c07641ed8e5e1d4442780f51e064f0c1ac94e483af1cbc207850d005e1d44010821b059253920e5c50d0042072c094c4150a1a04a20e9d6652aea29420e5cf871d3a5e040008b008343008432481a10026418a0e0c52f1fe106860d081c0839303d4083929c8383192432d802f00423e1c74e9057214a048c0e0907d01ea041c3ea92f10f6e380caec96171fad07060108d39037f086c0f541b58a1a2a620d0c65b0099067e01a954c8317004c8124187802641320c2c0211ac207aa094c439013702b4421402f813640bc04d8e71013606140178187033e08bc32584210e5e313c8e3945d228e00743de87b503ae074c3fc887d220a09540c5862718160d9435e85330b2604a4986419f8ea23ecc6708028830f026c80b402f805e026c7fd41858136058e010903481cf090452c409b805e1d442f788b10052026c01080e71ffa39cc20b86490ea200841178fb528ba2bc43de87f9139a095420087710e5209045d24161a4965322073d0711fda3aec330851302c1026e3a885ef116200a401780210a1a105404d816301cd05a65fc86f9176d058e3248af081cf008401787510bde22c4014809b01ce395c20a86490a1a10e4420910510861edc117921c81cf026c324850d1f7e396401a8b00813710542868fbb01361434073866102c300cc58040e7ade2415a04dce890cc22bc2017c09b183a00ba046c68323b500be04d8021030a00bc8048751049202a401480e702c6058475690cb2c5e57ac4118105220a3c9c04690ae82c31d4412480a9005200bc01081852012026c073816102c6104c3978021030a40243a8840f037e15343218c05173a0dcc3038c0f2bd603fc18184bf1781058e0178e71005e026c07384132a2a37620b0c0211ac23acc86995151c2e57ac0828f2d07aa058a073c751049202a4014802f1f65026e80b802f8136168c0269019004254a43a88249015200a4286802f2f66067a017c50d2a5200bc3248af101cd00bea948e031fae00bc46f409b80421d4412480a9005205840b4809b1f6a061c81c80352e164c0a0c3c03526e2436a04dc035030e143401a8fb70cb6026c5808e6482d300843a88249015200a40b0816905063ed4b6e8e1f1d760bac86d4187836a01320b0d01902c214340cf8187034106fe3798747232656b20d0c0331d3a0fe4852419f9fae061e324809b8e5e026a0b0c16102d237f474b909b05d63f4a0c2c7510e52587c08b821b071259ac379934f05a5058620a850d02d25ecc28680e79cb6370c0168b0081372abc3a886f90e8e464c40d92db0ce615ac8e1826480d3535442c884e805300a40ce4057802640b2014c0570076026c01080292326039c07087110e521c8c08a8ea900d21a34a95817d2ec2177425e9295143205da034c0690601057e8c9830081cf039c0af8201126a4d3c1c1415fa2de08e2073c03b0ada181c8ba91971112039a092c12502be40c202bc09b004209049918057200640dc0d0864d037d015e01f811500521c8c3948711013600841209193030e06142b680572dd2058403493670d1a05f4216819f143201cc47781c909822cbc0bb405780ae0c020c2d3230e46061436a83008343438cb7890ac80af015c0ff8934830f026c0b54185864a0f7c0d04161822a)) (q (ReplayFast.packedGroup 6 0x46c2508239298a045cabb962709f507560ea8305020a0dda182c52509423acc04087bd0a02526437f830522ba3a52182d1b308ba5b9a0eac305020a4834a1c81d4860b149404087b5220a20b402584a1061e4574182430fa9b646cc2428481250d012e3da91050f7a21f43fc804a860b425c1829084809742d469e8d4100950c2e1e38084860703848e840f78c8e03da179c22f0c821f0c3e481530ff25264181825482e30e940b841d59e5a3c6c71a80231e1d03c691282f2810b0214160830b0bde22c400992bf01c24c8c235811503aa02cc14e86c11aa603c4b1e430d93fa2a4c245848515561854546430b8582021495f80e1264611acbb681150aea07cc059829d0d823594078916a8563208c8828c0a810b02140099015010a004c160802110be084cb7890be842714ac0a7409d8e3a084c9bb4085858240dc7fd830b0a561c74599808518c20f2a042c52b0e3a2ccc158902f045e14ac207871d2c1e2ccc2f7808519ae3c3c04e8ae6810b08bc295840f0e3a583c04283fd26ee3ba404ec0ff17d50216295871d16664c742a18085013a175499042b18a56103c38e960f0042433c84b8d5f1e5a2b9c07f82b086170084295871d16660c2c738902f045e14ac207871d2c1e2ccc186830f202e103c1178ee919c24df410992ee861f191c11791c71f650c36794909326fa02b605687c28617103c84b90d31abe4dcc7f38213235d07b60f6874e860b413c90c8e9485ff3a040938ef885fb4ffc04041e3821e078a17dd06905eb004c83042ed80624ea20c3c187209d0bae0098fc085c700940ca42c18582000c16ac0131ff10b060018ffa84730f9c1f9844e80371fe443e91050095000e001801b04710ad67aa94931dc90a660808ecd1e050a0e749907900da3c3213fcecd1ee509b609d80ed144906ee0dd91e28007000c00d901680db54143da94a88037006c03681a284b30464340406d80da006a0e5c03515d9040e28581028223129c08881cb23c5006e00d903283974f64b0a96748377129c03d803f021e4f640dd401b8372006c0e5424b8a165a12081c423093a040c256967a81870abc06141e3a58a4f64b4a813e803740dc00d8e7081c7106c1f24051a046121c774401b8372006c211852b006a01fc3db8dd9022a4a3a00dd037049606e400d80510c82080412c803500fe1ed4416852b1d423acc136841b24d646cc1e1854308ba162408a96e7253e4bec0714051806a01fc3da882d0a5609641368c5f1d4249ac8d9935b0836117422f805107865b9c0f1975c84b300d403f87b5105a4aec811401b8372359c01a807f0f72209c3da882d00360964a62401b806a01fc3dc88270f6a20b4804950525763f6c00d8f1a84b311749f492bb1fb5092e45090308473000c11ac013202907b63d083530f2d01b603681b882e305c490c41cb9eb239c488b902280db105401a8aee803754d49f4400980da0022001c0030036068e0099028832f14ac54c406da3e6138c6054003803601b40dc80a10cb252e442187b723be1f3c20a850f11a2000c9d980131dce291c803418983b6152c0c4406d8372006c0368659082a004c0cb850715e23ec20cbc4150a0e526c42186590f6e020407f803d01c24afc2358ea9016611e40d1825880db006c0dc80131bae1054187404989162f2a00dd033009209fc02482c1003601b48fc90311bb2077c17881830286293451c819724b2298c5518547249a469415a833f06e9064e8c696b7016d01b6024827f0092006c05f820f03d9006e024827f03720124160801b00da064c34290b71a7e350c0e54193807a569c23c847f231a031433b868705360aac02986db100e064c1e083ef046a2c94818423589360a645c4419388f219dc23f829b0db60314ad386672b4e11c40c9828280db006c1608049037208d411c806d04422e3c1258475216103c6295872101e101b603682d50c2a1a148588fdb0a962b7a16ac22104b32e245608485171d08d600d82c100920ed407080cf08f206e411a825921aa42c4a628475044e2e3a12cc24b044e531485b8fe908ea076c5ad424b96962e3c0ed8258846b458412541a7a16211d456c8bf509222f9a067c6772f09006e1608049037208d416a801b2a4e569c0708cd505960bb200dc1b900920b0411a82d501c215ec2b3803d00ea0aec175801b019e0c1436082cb22921b6c0d3829505c60ee4936844f04450b8e01e80b485ab038401e8ad705f6549c8d095a707ce0fbc1f682ff05c62d943629199042a1a2416a819714890b5621182fd03a21134ba582d505ea1cfc09386350452500a17dc19b1705033ead3847f07760fbc06742ed96a60bfa11ad15f009206e417686870cea14d423c82fb0616161c5ab823521610c2e17d8076860b2d5c17fd3cf21610bf69e790b685f70b040708049007a2b5c176868708f2092a17ad3cf1e350bb602482c10afe19dc353847901c2092a175ca3723321c6a174c50b17a50b8e1368bca859b035c48042c18372012416082cd0ca63e5c85897a71c250b36024858d058311ac01e804903720b3432982c0859b3e5c85893e31d5d0b06a7588ef151a064c5498485090627f4abd8aaa832711e433b86870afe031423f829b019e1b6c0c9829997321244560428397122f9c0c9918d005509fe3299030809348bcba7922f037237647d980492045) (q (ReplayFast.packedGroup 6 0x4a34a1e400b8296002c0098e7f2ede0282005c751029610bc04d82c10316026c0a580a9001611740a7826f08a61284295842b23a61cf440b813504161c64078420b88a6225c39e842b246a1e5c1c986a9244a0bda0a7d497104e21148d880ff06863a1cae18e88801702a40058817026614ac16d873d026a10ac860811507da2ca495b96ce8017062c0a5809b0026418473f800b20c5026e0a5842f00420ce4105818b075a053c04d90028343103c253810f03425bf219cc3390296062c0188f512a4239a219cc14b031658dc7fa84a1081e10bc01090c1022a50e422e9377292e400c413884508763c04119c1052361082e20b841520e1053e0a7850511ed052e0c5842f029627fc02680211042082c2d383390466394c19fc50f11ed08ce4ff804d085e00844108232867310bc01088211d7608ce3229662841710bc4ff8021104201342d1821304660ce4b31414b831600c421789ff009a00847f285a304660ce410596dd1ca63b2428c814b11f6210c22e87b7039e53e471e420b9fca103c21780210942147ca86884328b6082c76442338b4e0132118c419283e53ec19f92b8817744140f092b90fc60d1c112400b8bb218fc20b95c3108e21f4b808841220a00c4a8d94b5008e16dc051800b28c64ae405d82bf046608c48894343883200c44138825108a5364947417582ea091a19fc48f2d561f0a193c39d0b8d062e0c582d48523045caf9418b83160bd2024cbe100922b32147c6510879062e11a818b01425dbc017418b851e004c737818b002610bc01080a90522483485d8b6910824414a6a97931e410a4620c8013005a476c46f8e8f0f6a14142839105184a08a4167920d052242fa0c5c18b0469098610c871d072a5aec3d090eb04c215dc22886da8317062c017802d2a420c9a0c5c18b104200b41a1433b8232294219cc5db0c8a196c76443319fe63eda192c46b039d0c3e23596f2861711acb654305885e19541604303885e11ec16041638832058a17ac0131bad0bce01081a285d7004c81542c78042407a042c113010908e6179808083ab1c7429581a788d65b9a0bcccf12cc2058e20b8e88810b03840424125846a405a044c01b00fd012e8838c0a80371ef400d87b4802300447fc801300223fea017c0131cdd0046008802100961d440179385024a058c009808882c70044017938500961d440b18021024a00f457483ab1555058e008802f02c64e14811912b206100be025802f0cc2004cb969014805f39c40258011005e58dc804836b02c6192c117817902c242120bcc22f24321f243fc82548113090452c8e6f045e40aa008c0890022068a044c0112065015e8a693ee8023012c0bc8089002200f43a88057110e2ba40d34179802200f4025875100ae221c574808920ce193c82d86cb081605e408b81d51266419416383b683ab340c6688715160905e632786cb04462e62044c0890096004401e875100ae221c57481788113012c02b8011110e00f43a88ae90111069e32a801315561b2c82f41798cae004c55586cb204d022632b8aab0d9640c202bc08900ae0bac025808900ae00cc009812b9d1e39fa044cffb00af015c02580110112195c01e875124ee0f440958fb6811351743db88430cae478202bc0e10022015c1e8803d00961d4457486570112045c235875115d2102ca7580cf2be611e40bc86cb15c22fb42428bf482f3069c865408b8d96152c60140898cae4024113870315822e645cd849309222e4425e8b8880af012c32b84a880a32c5407340118022014417a80511fee0044b97804a80a3014411a801080a3004402586612e5900467fd90331ce2004437f9017009600e4070805700a10216142861880a30144ae796f68023021402586570072038402b9017006a05e4a6491c523b2150c2a885490f6a175c2ec801101120142008c1c1050a0044100903081133f9c0448fda80a301448174085a012012c381836b0cae016401c80e1022a015c0428f0f00da04148488b3915762c3c28f9585164e124c59b40858e060dac32b816102f2532411585490f7a1fe440a825703ca0c240828ee880af1d44a1c93c32e9645c49a782b303560b4a025c04b00ae012c16a808b241a0212045c04b010a14940ea85ef1162008411c8303060a193411794ef072e022c421800102361edcb64807d01fe2b9a182c0131fca423211cc08501c200e402580130a4a00841ea830506061064a5b8841220a08e4894822f008a2e8403a919f244e0d74a3643058c9a197c861430380263f9474942398026084c84641d583aa0b5402541d5810a48340ea804b010a08e400990c900263aac847841903950756042920d03aa012c181801321910c0e0ea901300961964042943901c218cc3dc87b7104e210c08a94b71d3e38fc01a87b1020a0ebc2478aba83ab0214906808500960c0c00981d486070214292804b0cb203844fe8a99092612242478a8515562a4c54686152aca49220ead08b078e00d4aa690c680973fec0258085060603fcb1b84a120124ddc0ea42398a4a08e2181c04b02c639c404087b5220a4864811404b80963fea11cc38d0605075608294391e5d012e81b9033061602140ea9009009653141b8845d081646cc74a404b871a149402580ff0e421e7439680e12aee046c81a842523e621f4a40404b871a1494040804b05fa) (ReplayFast.packedGroup 6 0xcfe0058e708673002c81a4331801642d2187c00b215d0c160058e068607002c7ed42f9801642c217bc00b20b50bd60058d4285e7002c85b42eb8016386216dc00b1b650b560058de8858f002c61a42c180163f4215fc00b1fc50ade0058fc2856b002c7f442918016371a147c00b1e8d0a2e0058fb284a7002c7f3424f8016331a11dc3d30a520fac08a803901c24a54b8b95fd170a56240574231a8ca0f3ca9e8a82844b1b6c3cd42139c46284c75f420b8a1201a209ac54902690266397809883e7142453f41cb80163d620d4c1f9032f4dbc6bd418980163762003c38b04a6001c0c487f68257109409541358746176409a913c8257142409541638746176489a81359052208c28088090bee1264b9f4133a37213e2090c3e302cd028e294844b2b9611ac1ed40a1a6ee0fcc8fe4051822a0142009c51b080e109c250954909f204cc8da91ed052231dc9de400b8026002c7374051897e4a52017c11501c24a540b7837f0281002e217812100420bac00580a300a2028410081210ada004c0178135045e193480a814f095e401a09ac13505a901460509607005e406c3228135085e0484010802f00a104d61128163009a058c01a81210146086400581f9085e0084aff85432b0206a42c082cb1649028605080a30242002c217801100420adc11840a381461064b53842f02420084017901f032e072c09a864d014610640f9833f1ff907ce09a864d032e07ca0e5c1350c921934090819720063f9409a864d03e5065e09a8645042504d60e59607014710bc09080210146082c09a8197049e3dc43308fa9085e048401096f11fca3e820cbc42f024200840178f870c9a3d9209ac197183a028c217812100423d84051813504175e1c0cbc20b014710bc00580110146065c112c5a3042701340b141978832065c1098035085e002c00893710099084e21781210042084c1984197824200bc217800b002200840cb90a50cb64a5c8564197805e191480d40a3814610bc00580110b4601340e540a3814652dc42187b7299200bc21782c70241028e0518196834701340084197af0e2414090840f005e10bc0108fd31f6e141ca5d88471082211441e880d1072065c7ec872f0d96213c3bd877f1db21bfc1b184a70216583c267845d2b8e125c55980d3296205b2051c4a10a3e068c05141cb805e24147d740a38242103c017842f0016004400983d52aae028c543866d0d96423a0d1c42f001600441ca831682c300e407081e9022a492414e801926c904860d181210cb208940b081628243058c0e58013024239fa112c1630142002c217808f0021072e20c823b039608ec1128515001610bc1248011083200bca4d88d11086210400087b7220a021c08d91e3056908ee11d800b085e00440178013209a581c7b3423b93fe058a095c49d025508d608a968c846307e4017800b085e35ea0c4c7dd03110896005842f0492004410541ad847606b4b88420b805e3d520f9c02f1fed06de08c828a82c708d4017c01302c600bc21781f2805f002c917842f001600bc00880a1036e004c28a8c5d2ee23a941478c4d108639743db92bf23be524c2b38e8d0b7a38ca0f9c021205106de21781b705e6058a0dbc1b70a2a07cc00984190416526c42187b72926291c773420b802600bc7fc41b7801610bc0178011014100be0b1842f0042068c009802f001648bc813402f805e082c00581f9067a06da105c0130ca224147d841b7836e0284009800b03e63a348ef85150f6e210c147922f1d4907ce0db80a129c6004c8ef900683c307e4aa041b78406002a0b1c2eb0026058a0c5d63707125e4c0f982af055205048554163882e002c1d6842f031606dc008816301424c8c10581e10a2a2bc2105c46b264617bc458872902320c3c0e285052ea62bc465f41e1885e002c00880a11ef23f2a0dbc18b00164c8c0db82030142145420b88df00663ec20dbc46b04360cea0c5d5e92051058e326863f20c2002c32686450aa5018610b8060826b19147ae400b8026002c6eb4009a20a0022005c1b70016062c09a802d00fe1edc42181630cb2128420591eb0142002c0c58135005a01fc3db8843002619642f794b723f6113c8f08eaa836f002c0c58135005a01fc3db8843049217bc21781b70a260b020dbc00b0316513c09a41798036476a09ac0131bae004c81481350016062c32684172f11058e0058234813739d411790428017002c0bc809a8017058c00541798cb25e1c6c281639b1200ba0b0c5150f61053e1b48160809753e408e804a8017377c009800b1bad052e3978a5a826b004c21780212055002e0058013085e008481580312a9902ae08b821b0e5259aca9b80ab185904ae2ec9353109d03c6253810f05f102ee25393c327b2557a014d58d0e3a00a2051c04d2a1a572204dc2f50017062c0a5809b01765a74005803101e2185c09583052a361c9421b85511082441473480470b6e028c95c9463036e0afc1a381e1044a1f8a095d69d20064cc483740f180620c0c0bc40bb8316052c04d800b200603c4095814b0016400c0c5809b029e195430b83ad026a168c7348419008e16dc0518725086e518c0db82bf0aa202ec420414f9d0e3dbc20c8a572ed504ae0b1847b2cc503c60c5809b0296147c0059003002600c409580f0826b10bcb7a40f180623a1c2898231022a))))) (q (q (q (ReplayFast.packedGroup 6 0x1be4569845d01fa08bc3fa91b30c8e192c85340fda006137495e8829104620f4416880d01fa41b4276905e81fb190c365954520ba1cbc284877e806f3edc6df8529022a00e407092951d5205bc1b1811b006e08bc32387f4806f028429486171f82400c44784790df2304c7e2400183aa045407e8033006e058c0008c43188202247114001a6e600047004163884a37b46f28def0a9a058a01bc529022a038494a816f06c6046c4478037045e302c3fa87c30c82191c3db94c9214500de01b906d20e6414c428905e806f00dc24a40fd83aa03f46e18035095903f60ea8529022a00e4070929502de03f41a891fd111e0fcc1fb971706225624b2482e3015d07562948115008211ac93b92bf23ea5e4c906915d2ad64a7c88081d5005a12ec0fb82132c6a082c6809336842741b482f84871df9082eb1a87df20c107de7e08ed7090e3f120ead1f5008214a48ae9101022a11ac97d929f2ad6069c90692bf24ee101c30b81f703aa181c99b97bd02ca2e4c62441f7a3ea00bc95f8543241a5e4c25c88770426062e8958e0c805f3edc6e0912b1b89004e2948115084a062c0178013015700b49b4928e805f14a408a94892c225094055803901c201440b783c9055e0aa40a040138026062c4ff8dd4802714a408a948900720384028927f2a6e0f2415786c3002600ba0c5c46b2b95005e016943a8017072c00b800b02c2062c509816a839b00b4250851f2a1a4a3a0c5c1610b46105c20c81c682c300440c4400b802e002c034c5a3009a049200bc00b002e01641ef808b00d20a3c1a995150781022e05f934a80d310941458069011603bc01681dd2a2a2dc408d844d23c60e1a045c40f022a57cc22e91b3024901a61e189ff0951005e0e5800b002e00441f2835926e60a4200bc249015201a40c481150c2e038493f812b01160584207811501c249fc09580391d520f54216847923fe2e145638017016212cc201838f12250586207811501c249fcb1b851f062e07a40b08933063e097c5c9841481170f0c1d089ff078e0f5c321808a82572224ae380b280d3045430b8fb70522093c01c80e100a207a425f8ea924fe0afc0b682b529622df4365872f152e280455984852b8e2a3a005d2bf00d2002c91793550abe15bc095818b051e284c1cb412b887604aa005c069081611ac21281cd00b200b405f84bb16e20e5c860979300160e620e6c069039a124c1a941cd881611ac21290c12f2600441f3837305aa02fc1ac8127045e191ca014069a57e150c12480a900d248bc9aa855f0ade04ac0c583ef031e17648ed911b281d062e95f8543081611ac860979303160fc41c1848707f5062e2ec91db281e1ed46ce9105061e53541b8412b881611ac16d843508020c1408a90c12f2649b41d284c907ce0dcc095852b05d501a60c581cb005a102c235842521825e4c03481cd03ee0754165819d04160e12165c46b081643040dc41f7881a0fc4bd18382839b011c3ef91db06aa0e4c19487b480d35e4c235840b2182045402082bf06f6049c0fb80d3016202cc8c682cb15a6141429580690569062e12480a9039607340c4818b0405073630b818908d6102c8608115257e4dbc0708203085a4584901953729a249fc1c481650a0a0a24855857f023614dc260840305a6126417992fd039913768288c13209913661fc808f024912eeb7287c08973379c6f584871b3512b66e08dcb183e306c044431d863a4452254c7df07ad126e6968089214500de2a595a5006e21bc8268497905a551224ad0551ac64182249c3972256063a07ecfb7044e0e8407e912b14963f3ca4e8fdc892301347c143c38786023c20644899b765512240c429004111ee08e838488ef048c1bb40fd9f8e03f47e04473ac6a3742238cfc127c63f12231c42508c608bc32381db2256500c08e837088c70bdcaae8364856f0adc8958302806f18ec01b8cae85a30864293871d2d764f5c2bb85e703da458436d82d10975116e03d84a7037617b49e1438b8a4e3c22003c1f900760f4c88c95fd00aa0b5a000c1db0c8e001c000838a800f076c1178647000d115e25381e288ab146c5ac42d785ba0b5c8a04453843e478c9e1817b2a8510c621285d9074644d421888230dfe5ce212ac36b0c960952099c13309f505ce1ca927f0e1a05cc0699457092a1b243cf42ffa7ea48620ccd31d0e3a17140cc400b80160bfa05fc00b017d03ce00580f2863b002c18e444d801652f221ec00b186110ee0058c328873002c86944378016356221ac00b186d10ce0058d5c885f002c6ab44238016355220ec00b1a7d10660058cc0882f002c662441580163592209c00b1ac1103600590d08803002c70a43fb801642ca1fcc00b20650fc600590cc87df002c7cc43ed80163e521f3c00b1c210f960058dfa87c7002c68e43d9801634821ebc00b21290f4600590848797002c84843c7801642621e1c00b21250f060058f7e877f002c68f43b98016348a1dbc00b212d0eae00590ce874f002c70b4399801641921cbc00b1ed10e4e0058f28871f002c671438780163c3a1c2c00b1dd10e0e0058f2a8703002c796437b80163b721bbc00b1e4d0dd60058f2e86e7002c6d1437180163c6a1b2c00b1df10d76005906686b3002c70943558016432a1a9c00b1f2d0d3600590d48697002c6ad43478016408a1a1c00b2061) (ReplayFast.packedGroup 6 0x2603f87bd0f6a21f40044027828600040bc81a90286023c0008061026a009c24680ba82134aec77b40bb86a602a4687905f025a4aec77e882f093a06ba013c3530c2e009c163882f104a5bb2047c08f00c3050c064901d0176050c0648061084a375418b814301923fda05dc1790286000408481fb2e32168c0c180c900c204d42128117017605c421285290216054c809863d0a122a62085c82f06ce56dc085828282e30e5427e8264817704d40a180c90002060c2d181fb2e32045c6f985291bf24aec41781af02a612741ca8d9f022a02ea08bcd291bfa34940e34109828603240308179026a07340c985290212045c82c81711c0a07a480141718c2e061208bc11702f2101c2948143000204d430b838d0e42531422796ff094a0a14236833305de4c4414b8224821305e40a180c90326101c29481cd02e204249e1960f05ce512a084c193039a050c064817902e2024c084852d080e4e2a0c9c179039a050c00080c900c204d430b83db2e3e08e410b823703e611d401f8113050a5d6419a819303e22f246ff41f387b65c7c0f9908e847305e403083db2e3e109411c90791bf2054c294811506cf00b49474239a57620bc0a9901303e714a40f9415382a61edc2a291db1c0902160fc803b2e560f4c88c962b241e01541b382dc80c3050c064901d02860324000806102f208e47fb8877175a150c0e880848473050c0648001026a08e40d48143000203240b88c3b025a346c67e912b1a6505c60b8849d1dea08bc1d04171877205c414143b9a0a656a482642399a524144692900b045e006c8438239221d01860a180c902f2018469a82358a520142030c143000207e4030823487433c349658f12846b050c0bc80010192185c11a9079000e41ec1dc95a8846b050c00083a126c204240498055046a2b421d0c1cd00da0e821dcc179039a050c000803b093212741d080e102124f0c04980af2e2e49fc15943a18286032477241cd8286032409a901882f3050c06483a1049200440e683d707b20f8c0bc83e487430e841d2c9ff02d50e860a180c909b2061a1c9c3b9025a01441c3850506920f42175c5d92c0107a60168cdd1a62126a09ac13503ab109c8fe413583d204d41178425096206220e6c035045e092421284b103a904d60f4842506fa0bac09a8c1d05aa103c08a81cc826b050c064800103d204d2175c37d03d20e4c4ff82eb05a90e4e2d1804d02d50df60a180c9024907a60a181e88013109400440e3874a038a061c2a301850dc624084f08257453409540038492000a12ec3fd04b90c2e205830a86ab31cc0104329af3e0082130d10b004108ce2348a64826b0d540c18261065204d46f68d0d1a12071a09ac3290a463744a1c81351dc21284b1b8af91fea11741194135884a045409a900084c30d5401a842507be098416a835d0a3e045494781cd104a103c89e82fa84c3185c02689ff043250e41c284a10a3e58dc130811500e608dc0ce8105107d0d56092842707b648521a9c03510ee15240118d471a9602220f4c0c900020d4c0f481a90347168c0d141e98b3600441dc81e886a70324000888f03350ca6b0889fe83530f4cbdf419ba1ee0042064c00103520324906932303350c7eadb90268337010c194819b0a524574251910108f20c7a194c0a905c714a458386c705c50c7e0cd822f084a14a495f846b160e150c3608877111a4454622419b879e5194070807703362912171c52923ea11ac58386c1184e341c680888d005a1eca064c1a9019200020f8c42505c5078632181f08193494c0f080a2816b2b4c06480b485c72a0c5438a7d1516122c3109114835300040d482e285d710941758317845e12c2175c01106ba0bec31d858c85c70044ba742d785aa1004165d59d10ed06a600093b7000206a48d141e1879e0782163d06d2a8a417215fc3d3080e1112147c12b0c7202c2017c22f084a00bca2e93df09621ed41be8e0a805f00bc01684ba84bf15d423795bc849f0b0c8c985728417162c5e48bdf09162b2a0eac2d5058e10f404484008117168c1ee808a832b27fc09240bd8f6a125c1e84013809e4c04026400b8aaa06540b640018016000405e801303aa3d441178207803a3d5a0ead5ab1ea902f600995ab0b460af2055c0392232081c1e9805505ae01da009d5ab0b46004c05581d5017a082c5098ff92366476c4808485226d02f6294824f189e05cc2038cb31f8202f4666950d094e07da127c02d1f7e32e465a8fcf05fe0c547e9868f2c6e13847e441d5802602ac08a95ab03aa082c50984312001082e5098ff683ab3eac0b9d32925c502ae11d95ab1b7e02ac0b980231bad05ce11d8dd0815737946fc97992431004e29481152b56168cb33888f2b9647f422e95a707e60134b8b8013084a02aa009c6171bfa37e4027847526b620cc41d81731c0a464c5f84001801600040098f5d03aa3d049b98f5483ab47d40ea802d09763db47a196351ecd07566db8daf225636c20b1cca7194a3e8c0448f6c806f325c6498f8501123d92009c0131eba3d04b1a8f568027004c2488f41006e58bc411882d2a8a3d5a01bcf55002747d46d640018016004c0ea8001005a00dc25d8fff2a2a3fda01bc02d09763eaa000c1d5000200dc0b18ddd26e637520b1c529022a185c01c80e1252a3aa40b780a106c6046c095888f08f2)) (q (ReplayFast.packedGroup 6 0x3cca9e863b154d00a60b98009005201860038f50805300a401dc0472656490201bc00702d500a60038009084a00b401d80610002060c0148f651932324c64b8037192a08bc66e87c1062a00fc88a92c11f06074406980ff0ada12bc30c8ea9111e5d8413f8191037500a600093230051018601d8007005a109430b80d727225d3488a87ad162a109488a822f000e56ac4168061185e3fe2030c007058d00ee0168047000e002401d8aa1072d00ee003842501ae0c72014c00124a600b4003800902c633747a840139fee001e01d8407000e01840348013005200246ea89ff043235d404f81eb0222037a04fc09f094e043c04980f127ba589204fcddb011f5eac6cc4077822203c2034c061000e308c034840b04920844009846b257e159c04f85bd273501a60098061000e00ec9298ddc807700ec030c2cd0051004e01482cd0025001e02c8007002500ee0098189000f00ec00386170b920924053821900c100ee003803b03f2185c9299465079e342c2bd80770b0e02ec82040078076185c0038029007647d42f781f91e0e27fc80a84072aba3b940678427036e03c201dc03b110e01a201dc0bd01de02f41a380fd011e08640fc803b0052185c2c5954527c60f54bac8b55105e20d441b81b9024a1edc412882b107a1f2c7f29479065a1bfc9f3819d0292051c2d985b50f0103f62f78194817b0d0c0fc8347081600a4aae838508d60cf49cd408f93fe0f5a009c617011e02f405580132b5601346ea40bd811e004c6ee91f51e0d023e009834303120134917812480e338249d18da480d70fec9d18382802702f4047807100d635d401480fd0a9a004c9b68cdf020e06fc80340fda02a033e143802880d702f40478071005201ac06785431f5e0cb49b68d751046041c4168fcc819f01c404780bd00d635dc7d78d7529921ed47d68fb52a0a3b52035c4090b46086c39496651f5e01acb348543227d02f6038808f017a0d1c0279301024902f605e80730e52086c1608303105620bcaa240bd8052041c06780332bd602f404140cf85820c0c2449478811f01c404791f508d6073c04fc0291bae55746cc408f8b4649dc1ee93cd068e00a4aae838480e301c44ff901d0fbe3eba038c029011e01c404e955d2a8a20dc3e593e70236478c6cb87df1b4d01c602085a30c2e519419183cf019e54f49758539013e01dc03880fd22c2323c1059028813f0f3c19185a3013e558405d88d90aad03f631d8a84811f023c9e6802901fa1f7c1fd955d070503f601483032aba0dea064d08b27c6427205dc3cf0b4628cc5e38230813b38343ef8dc4811f10043ef82908053002401482bd013a000401f80290012023c10c8f550b4600b402c861707b65d647ab9653224220bc1a083e8813b185c0048001011e086412480a91b5a018601f81f900c1023e014800913fe3d52014c001049202a40048029080a023c10c8c911099023e000802924a600247ae808f00123d7c95f85430bb218eca074095836a15e498b8219033e5994b5d84bd053a0aa436086c3195a0e6c2e3408f801236b48fa802880c710fc54c406184ce098c1a78451048e0ab41219530805300240e54027a256406a004c00900c210240148143004e000409a84250a52018c0b980a9022a3ff4669809d20063fe409080ba80c704d40318ddb011e0bfc6eb408f80c600a46e840618052018c0c4817302d500a603181430002032400480610286018c0048001043204541358249015204d4014812b01920f7c0778a870d960672031c08f0012050c0008063010a185c09a803b004e032429480e1022a4a54754816f01420d8c37c847902360a3c22e92bd056203f2047c0090286000430b821903f254b4131837f26c201541234063804e050c00080c90346066a013c14300020324004802706fa0734030806302860004004856d0c2e032458a81150cd250bc047809526a21f243e287f9106256dc83c8255211d02566f98df91c0a0dac3258bee811f379482697a926a1018e004814301920004013837d039a018430b814301922c54031802d26a21f1441895b7011e3374844408f828603248264063828603246ff8de5225637e2030c40906c25092013c143000203240048135004e018403180e1011e087434981c1050a036c29e8c47022609dc04a95310aca15dc0fe815d01bf19ec0d2408f81c22ed4294811502de0284044cadb02ed0216b9583d30ada0804a8f920f15ea24d402f40638c2e102401d8219285a07e404294232eb254b416493612526346c6998c091a7501860138143000203241df83930021009e0a180010192002409a86171a560f2c6938529210e009c828912b2e36426a013c529043207e4133826306fe037c03181748013009c004806102f204d4044808f02e600240138dde811f27fc6f78529080e023c77f84a72a1a5c9c830408f824e0232044ce1d02e627fc8374027804e05e400481430002018409a8089011e0bfc814408f815234442949061257620bc41280e1022a04b494a92bd02de0d4422e9695028102260bc8061026a41bc29484072176486489587c321b254341e983ea804f27fc0304009804e023c030803501120024030808900c217640bc84250a52101c08a8ff901770e8c95d882f104a202c95692bc811300d409a8425017608bc2588c3d1872022205dc1351ff9) (q (ReplayFast.packedGroup 6 0xc1f893e307f5000e0118003017702ec085850b06ee0c3c08082fc800700e48f193c312d6294c9e5835701ba524406180030cae0c32085c13b0176008c511852f0ea2000a084c51b094211f4aa440fd880e146c01b40f782024e3a079cf3311423cc2077c22301f60e745b940e78a36474a018c0311995037e203842900f6129c087809323c64f0c9ec84db027e0b94b0a82af0cd600cc05996fd0a4e0aca067c11d0193048c77540c788d60464a688ea924060a2467740098816002205fc111009502f628d8407085201ec05e40ad8942146c214846b257e0c2cad58269277a1ab445980ad04de13e43a19272815b033409c91ed035a31da030d3ab27cd00be0208405079a0ef423383ba8047008c0178061015a415483093e3199a41ba05ec4ab006502b601191f500c200bc0118def01ae00b4ba6939120de1eb4617906080c327fc017802300c202b4ad0888f019102b600090a9218e54bc9f190de8157101c88480aa80ef11ac1344033894e01ec33596ca805f008c0178035015a00cc03b81012f564e8c9c7905f080e000482e851b006e418a03bc023005e00cc03b88a120be4f8c666906c80ef008c01780ad0066101c1e980bd017e10a4b8190032472031c9f180771df5031e77b905d039204447fa40bf804600bc019800120c64f8c6669070817b02b401183d3005e00cc91c87a508e102b6017802313fe374405e84a1015902f6203804724821ebca86851b015b0bb47fe403393fe00be011802f006602b403080bd0852101c8fb888f221209b409e90890c9e423a05ec0ad005e3b92030c02f015a3b940308dd4815b008c01995a1004600bc235809f813e0404029813d1bad027e6cc80d7005a014cba680ff013b0cac7754033805e00cc034c001203d00ce0198001059a36a409e8e0e80c30404029c02d248500de1e9949e805f008c01b802f014e10a401c809300f6012c08684072786478c253888f05c2585409f84030d6e3aa415792248097101c0784037805e008c00091f5203d00ce8fa8022805f00bc1668dd4805f008c014c4050c35008e1d2801b004604940b58029070a04f41a3402983f20cf403982f10789008e00d8125279a008ca2e808102020dea011c7b5220a008c1bd93d10605008e019838527460d1a00ec1010705006e16681888027476c92e85608013291c0784007867200060098009004608bc10380090026000400393231ea9001e0098029000e00240178023045e3d54a64801d1f22327464d801a805f00bc8fa809f072d00be6d782cb1b71008e00480610027004c01b802f0096008c773402f802600dc117802f0052001c004807b012601a40869691013a02b401c84a72786478c7f893d90a36585409f80af0556014c0c083132c4502b630b82411fe2149c28d87471bc6052c6ed409d821a4fecb48809300f606241c784a72786478c7f887290cc600e4a41939f27b20684232868d251213cc43896152c460a3405740698126185c120822f00d2102404e84a723c6043c078939b27ba4f642668427087e116426a813e813b374c0878107141101a6039810728f21ed488296b9181500de0178013000e00240348037013a05ac20487290232115477097ab1ff90276049810d290605ac204810d094e478c7f8872927b2149c28d9003018e0e7cb8e82d2806f004c01a8007006e3b849d18ff8806f004c0038ff5020e51e43da910523c6046c9f38ff8805f004c017804b006e02740118f20813b478c08d80ad181500de009802f0c8217641178425006a532443b8bad029e471401180cf0f7a153c17591f30ff25494370960b22ad00be0039001006e101c03480070182334404e84270a36128420191d3005e03fc080810706563fd477081d301264f6429f94832512087a017c007013a00dc213806900264e3ca3c87bd0f6a1404017845d04d23fd42a29003004e30bc82f409d8026176401b84070746001c212809d01fe04040838ff5017a3eac2a8945d2af21ef43da845d0a0220242fe84992c1902f6003800902223b8204ec0130bb201a41d1800700121094a3c87b5105a202424c802f08ba078c7fe97ab021100be8d88012804f0f4c2214013813a02f400980bf005e009c00980bf013a02f480a802fa64647d4003802e817f02f404e8013005222e405f856d01be08041e984af01ce142c09197b70f8e1f5c272900481bf22e46ea40bf813a02f445c80bf07a6037c073d2392031037e00997b70f861edc33c40bf813a02f445c80291ba902f6009809d024a185c003822f01be00a405e938501ce01cc99180be81cf039c89582f5083a5d4a073c43706965d4a06fc241119102fe0038107017e0adc9e68462817f0be47db921900664c4a05ed32326aa02fc1ac820f0c8e28e204ec0bd002600a404e901d045e10943208877175a033c2a181d105d616242d48dd520360f4c2e840cf90f221fc43e87b70ff65204a028080813b027492992bf0a8621dc8fa80290316388a04ed5ab23ea4afc2a188770052388c895809c817b004c092800700520b5c04fc22f0c2e027c44380e70c2e03da04fc007045e185c04f40bb823a11da04fc2410765004e0038013006e3fdc02095b523ea4c8c00380291b8237b42398de680d3001c0148dd08027001c01480690026001c01491f51ba101a630b82d5030e0bec91792bf06ba) (ReplayFast.packedGroup 6 0x206189861280c3129c001840f009601ec00084030bca043c9e181cf273e4fec232863722da0abc209810912d5012e00185e30042102403d84290047129c201401d805a5d32001c003003a00041668de0803b012c030801d0006008c00080cd084e47d4073810701023cf408e82fd218d02060838369084e00040778081029a123c17e91b12119020608380810f761f5c3de883d06d2109c00081d702b202dc08d80272a923cfc396877c81df02043dd87d700020554a80811d016e009c79f40e780023c2c807907d023a0404a4988a10f76420c3eb802701f637dc80940cd8096018400e80030046000403291f500de0da408380810f761f5c91181550a16123c8d8909e80df3c2c80597ab20f9012e00e806f084e0184025406f819a018401c8093021e478c4b58457015e294c0659363098a01ba066c061003a037405ec407094e043c9e1896b27b2218422a409f879e27ea030c01d0006008c03080cd0276039c00080650232280c04f867d017a3cfa073c01d0232101c3908527099a0fcc8fb40cd8232101c134845508ca1c84064c4a10a36109c099810926ae46d205fcf3f21c65eac85640b79e2e228479d409f82023cf2030c119003a101c01182492786478c030809f0622465422a8a52813f00749e18119080e027c28d84550632281c52481511485027e00180230492046425393d9003a01848f18407000204444b5961514a60884066971d016e027c5ba848b16f102de55e809f86de4122032c11d02463cd2030c4070715007600083390007000c2038061003a000c011824900ca22741ce406580c200740018023113a03ec124922080c30b3404f8065003a000c0118249044e018405b93051b92083c70d81db14590186030809f80ca007400180230492089c04f80b71c3a37f43d28dc8816f048c50d808f0275027e0118249003a089c05b903b003a000c011808f0276027a05bc0230492007411380030852101c047813b013e402c1b4810701021eec3eb80b7004e00dc1ce850516ee075c32b8f36816f03cc073409f8492142c0918b430a4e03ec290408f880e10a4078406580ca007401182490446000c21480bf027602dc08e8a1a80cb019400191f508d600a404f406b823a040a032c06500d6000a036c67d1b3101ae6ed8dd51842037c047406580da09d403280ff007e00740118249037601ac10082232e7501b60328023003a03fc00184290492037c03583d3004e03ba035c01d00d604f4079806d200d019600e80c927f62b14032410ba7c6402a064c00301be0074214802300ca032459a88a105310076001801d0216291c08c846b065604ec33e82cd1b31042e00e8061ab42000a00ec01d0006046400d888f00c201c609d80ed140604046cf8f0d2f4e3c42030c035059a023c038401d803a4074001801b006a018407e810a80c3000c00d8119080e10a40118249021a128428d8060821b00d4085c0b72f564e8c85d40b79e664f8c790401d816e0072030c26908aa01842d884650e2a04243a2810b09f6589c8da82a3191223fc335410b8e2a046401c8249239e465409c82a30556024406e866b047a02bc14281e7041a18ba05bc0b7000503ce09e90b91142421a073c0f31e2102de20385052ef9007601182490006006c08c840708520074250851b04d2115403085b108ca1c540848745016e13ec0739627236a32240a240b78852101c00d80b681cf1194250803909f624bc64784ef0cd502de38a81190072473c09c82a30122037433580af12c20a140f3401d8046000c00d80b708520074064c3d3004e040409d80e50cae03245a340e59e4a4f8c79b401d8072046400180bb003602dc080801c817b195c512401d8006008c124801d0276288c51085270256289c24191b320b209b2032c065000502ee23c80c51d5102de0018119016e146c50840b78006006c08c8065880e0192035c06b01e64e3c9f18f1e80d703b417e8f0c80cb04ec00191091406047400ec12301e603b200dc429094e5da406f80e701790026205804108d6043c0498a472dfa5d3c05b97632b0d000e00d802300060194215840b001248bc235803904920394574819d06de11ec00e8119073a488200ec4a12d2a132400e813909ea0d44180401d944a280c32b801c80cb11ac22b80ba80c31284098400380ca000c1eb803500d5000e011800300ca0394030810b0cae0dbc01c8059021a532445087bd0ff22054b058257045607440378019236649ac22e81e5016203fc08c92f500e504361c3813d07a1018600180650046034c072847b00c2145c085c37505e65e441e3406180c20dbc0ad87d50fa61edc88293e729920f42030c37505e6040403040e58492147411f8817298601cc596924480cb000c250842b004600e4087809327f60fe403285050a2e474c07280b108ba08fc08540e5a3c604dc08784a127b2024c03d80e5021a4a2408b4065a786478c049810f0072092403280b1015e117411f934f03560acc08582d305722bca085d1b3078d01968f18137021e12849ec93c3012601ec12480e5021a0e7c08580650bc219c436086c3082a0b4c8c58a4480cb03948f1813700ca044c08bc415078e114c3d282b48217042c089c36f0cae29d2086c0e5094210ac01c851d047e09bc8e994c3099602dcb1c92890e3215540bd916a82170f1c450834c8007)))) (q (q (ReplayFast.packedGroup 6 0x10a41a2945c800700040018f61000600540188009001e006c9828f5d000600749198f56801f000c6d640098062102c00a8003049202a4004800f008e00b401d842b0942006c28d923923a60f347c780d1185e3e943d6805b00824afc23580ad2f5e4bb406980c7016a266c16281688077012c0188009002a003c016802900060fb40c787b3090e034c765804108d64a0a007c00305b656ac6db40098062000c2d180090856128401d804f0bc6008427f8665012a081428d800f257e11ac03c806d13363e4c7a781dd00b9013e0048031015a006a01dc009085600c42058003002a481c16d4009809600c40148031002a0022018c015000600c444782db0782532448087b5236620b424294db031d00c600a800300623b2c01d804f299246cc48087b5090a441441694d529b63e32027c0031b62121c6da403b80060182018c01b080e10a4011803b0bc6037a00ac01523ea006a011c07b004500560188015003635d40018ecb009e01867c08003090e3df2027c5e30852000c76594c903de23ac3da8f8d2a0a3dd2018c015003600c407e804b80063b2c0018f5b090e3d5a018c0031eaa000c24f8f5e803b000c7a8401b8006072a00ac07b094e005421484070806178c00bc01b011d005600183c1031e3064a644003803a000c9aa932308d64afc018804f002a012c00b84a1277a109ca0b851b0c0e1684abf817e802f005402780310002005a025c001070210e41d3825302024eea018c01d009e00048fa8338803b0004027801d000e407c0278001199a40aa00ec015009e01c409d803100e60072018c003002a013c09d80310002012c03883f307fe039405b854300c20ff420480bd03de5ef405f8165064d0186038800100ca149c25b84b5017e04ac067404b80620fcc0018015009e01c4204800100ca04ec224808100de452405f84b5019d00c600a804f0002019409d806b019a012c07280d700620182072c00100ca3c5c846909f27ce216419740cd80e201ce1e98072816f0004032803507624db44118101220a4f9c79140738002019450f406b8002013c0018015027601ac05b80710812019403980bd88124c741fa8448816f00040278003002a04ec0358071081201942938073817e22f45128073145605948c9805e80e71d6c3aa8a272afe28a2037c071000201942939665017e01bc083836d1406287426186dd019d01ae03985430006005402780710812000405b806b0c0e1c7439482c922920c9c05f406b8002131c266845d01fe0464984806f1e2e415c035909e816f01c400080b7229202fc28b824e816f1024168871d2c76131c0f686a915aa1b6c228839080e30004038401d8002013c00a801780ca000402580d7002e107c00e40738002013c00a8065027601cc50f408180020054027852700e101ce0008015009e01c4032813b000610fc2939149017e22f42d080ce80e30e041db97ab0755013e001804f065101b6010840910aa131ca7b87ed0169013e02780030a360082027c003009e0ca2029c0211172097c2f18429295a102495f846b0ac649b4263871d0199013e001804f002a04ec01088b90852178c95f85270179013e00183290102000c01084090bc602dc02784c3023201ca027c003009e005409d85e300e201b40f782ed01de014a05bc0810b46005409d8003004210a420485e3016e12dc20188bd009a03b205bc0810b46013c00a804d00e10206027800307b60982027c003004210242f1804f0a36265c26f404f800600848fa84090bc6005409d808101ce04640278037098601ca027c003004247d400a813b0102039c08c80ff085210242f180b7023a0394027839d0b5a24b420140e58006008421491f6816f008421485e3016e4db4a3c85430f6a1eec56788130fae039478e80f51e09039e001802123ea005409d80810852039c078802707a60e742d680f3023a040457140f3802a2c2c083900b27c63c12078c015027619f400a8003004247d409d808101ce10a420485e3016e03c4027839d2322100a078c0210e3a149cae784ca81df041c80540e7804247d42f18429295a07ac10e83290042102439485e30c1610a42939109063502de78893e31e19020601084290bc658cc8fb808106521c4426184c1019a464405b83a8819f28945148767144d03365ec807928a102f65ec8079019e22f41b840b785be096c1aa4081804210a420485e318a20c6c30540738d3236f4305404f894a008421484090bc6013c30584b50651013e5ec874b04ba0a948b9404b8002387c9f18e0e802b00541928002803b383c00e90bc80770a8c14f813f2dbd0056001804b002a00ec204804f084e146c7f880f0809f478c08d810f27f600040258015000600ec204896b055e013c2088073211a427cae68e0280e7000401a806127c6339c70f40618002383c17690bc809f129c03d84030c6e073a01dc001076e00ec1d34015809601ec0018001094e01cc17880610822024c08791e300724f640278427017a294cb0a82ab019602bc9b28181002a1642027d1e302360edc08380352742013c1984073894e012c03d8003000201841fa8093021e4f0c8f1803927b201cc213896b2c2a0aac06580af03020204085908080e7043c9fd84a7273e4f6401c91e32786024c1fa807b082601cc7f886632d22520c27984652512585434680af10e2) (ReplayFast.packedGroup 6 0x3902027c0011cb9012e0008ec6808f000473b40438002398201ec00118cd00ee0008c4a8067000463c401980020cfa006c019001a02ba018c47f018a11e4ad3829b0cee1b645e2402f8016112c000864b0a4e39ea005c001005e002c8fa8e7c801700043778e450062002c74240318c86400c013c5270895002e00080c1028648e4741842118a6029c2038617006200cc013900302ca18f43978e87001615743948ff5073a16b40838b108017000407f800b039e38b2019c001006248e474184070c2e0fcc2258527200618f43978e870066133cab8805e8067149c26191930e522c640838ff48063112c0008e7f24723a0c30b8527097a569c8018475179e1cbc3b38bd128ee2f32017d239005e400c00085271d065c7c1748e44805f000474185090e5e1d4421086171cfe11d401791e31c5a1274273885310624e04742803104763912018c0011d0611d408f8b450fde2d22017c0011d0639fc23a872f0ea2185c5b593cb17a1009630b84d30a220262010c08902dd00762ec863b04a1006e1ad93e50489005e010852900a5005620384c68027176431d8a6c802354f410a8b52801f000475f400b8a16047ca3c87b50f7620343eb84e902ae46c2004d4f716c1001e214802e800701ec2148017080e129c2f184028003003c00580070012000c0009611002209f481e401180120004815400f801200046f0800b000e003c45c840900060f3c191953901c25c7cad392ed013e0c8453e400f8022005400d8013008e002c00384090012000c0008529001e4cf47ef8ccd1fda56dc243882f2dae3b7a007c047000e00240009063083e4ca466680872d72003a00dc0090002407c00a80110016001c20480090006045400d90c11fca24cc23280c88037000c0058007081214a400e8115007e00b405d800f264e1ebc3e192c92956034c0e881df003646cc2b6845d09d618649a78ad280370024000801a801f0024000800f20e1007608a84a701263fc49c4401ba1b6026c9a8401580220164003800b0012000c0009611002a427c29494250dde47f41f983f5211a2be40cc84752b4e55548564015802201640038003009a168ca1240118012001c00080111c0600546e6945d0f6a20b470792bb199a387a008c003000e002c0048001002214a408a823b111e4a54050812b0df20b0c85640118072000c003823b0021005600480011bc2002c00380090006021401f8001002234e469b908d025a223c78b8487213d004600180e1000e002c0048001006a14a408a80a102de0a3c08d845d075e208c88293e72055002e00580072b56001c00880a30005004600591f5000f0024003400b802a0004004801b203e000c08a80010012101c29494c90f6a46cc416845d0656512c0058011120258a485e4015803600240018001002a42a4846801d20ae045411d8039111e02ec852909f0ca61a1200ec0030036000400480151a7208d200ac01b234e000a009c00900d10046004800129921ed4046882d024e56dc791400f8012000483184871e01002e0258dda801300241948009004214a400140098012007490680028013002481d800b001209f4814400b80120074001800b080a003c70e83cf113e4c14870955921b1003e004800b085200740078ddf08ea0f3c19195a714f9003e00180331c19002e004801d00060fc4200843300220fec00593cd07060d2428280508017000c00881f903ea065a004c01d0016004c2d18015004a011c01892530012476c3dc88a726b23ed2004c5a30062494c0548d0720ba3f140078008806300041878399085e108c20f91db120212c43de87b50f72036406a822d0456140441688a705261344938886b049a1562012c003260a00c200ac013003a000c00a84290079005600a802523b50056009801d260a002c0b080028027002c0098ffd0076005481c403b8016004c00180311bb600ec00e403180220f9a009c0130062476c00a87b5105a0c7a018c013003a002c0188429000600cc021804b9bae121c6cc4043885200ccbb28c23009500c600180110312476c00a87b52d7e0be2009c00b003a010c02780030152004c687804b0425004e2028003002614a4018900325da016e3658509153500c6001852d085202a4075803105c607da027c043080a000c054889f2006142401d8de7184e0d246cd804b885214a4018403b8076000a021c00300220bdc1ae83dd011611d4243804314fa0d94ad380c525a900f61e69214807710a4019c3cf242900963da882d2b6e0d1a005c0032e1a000c12480a9003a102c00581f5004a49dc95f846b008204542a185c50b7602ec8ed89010f7a034c44685011d5214ac12e84cf0dfe17f41f084b104520b3c9508630804b000c182843507ce4afcbc9856f0abe0dcc93683490a0a4572005c01d001601648d1400b803a06240198003007a49dc2358203022a0384961803b016202cc1c4920300ce0aa4012800a8077000c12480a9257e11ac101811501c24b0c14084bf2d2a479c0e1944102da0d7c3184033af26000a018c40b00f6512c01185e9046500be2948407011e5a44019401d80365c34001401b824a007400d83f90f4a0a2c0168047000600fc03f926b236624043dc854308ba034c4538827022a59f48e692130446029200ec00302c2006e26c8002802b00b48ed81df01f1003e2f5802e8013)) (q (ReplayFast.packedGroup 6 0x1cc32991dd0bfe01c437f8529034d000e000801923ea01a48ed87b5105a56acadb923300ee0222000c00d000e006400780010476006420380ab07a602cc005800301fa00dc067808f0a0a522c03d400f817a003400c806913fe003c00d888f011d006e05997a700f5003e4ff807b0226023c13e8068801b02f412480070032006c0078529022a08ec0708055252a02fc010802b26fe56240069248801f006c0038019007a003c001802507a6031a012d7470031003e01e801b000e009c012800f009201b405180ad014e027c32b80448093003c01280270492006401780450092037c057804b03fe0212024c027004a003c1248019005e01142828407013604d4028934f28ee0164100820918f624d46e784cf023246f402482272db240fa02cc0392bce579403a82bb25560032028c2dd04020124b50804280935a8402780c929160142022d1e308ae25ac529845918f60374024400f804a006420383d3087e003c03380c708b60182012c027003201141e9800f00ba0224033806502160092022c44b0031009e0138019080e149c01a800f00ce031c32084a7022100f600d803d0032146c21382be807b001c00d803d0032146c2508035080e003c0338641022100f600c80fd0135006e00380350492006403491b323b611743da87b9105a229c00d8429008a44bc01e800300b247dc0d8888f006a00fc037809280b30064447808d2b6e01c201ec019085201a420380070a520454ab584c92dce1674251803d2b6e01cc25180190a52044c203949f009e4acc07d87190206170c12e403d8226001c044803d01de010c95980930d1a4d0c0e88102808b01a407595b70362021408980de803701a48ed87bd0a021ed48d9845f08c2117462a83a30032049c052801b008a14a408a80b900b25b9c37f949901ea03e404285df015d016600c8529080e573ca254045806a0e8c00c8407011a037ca6484210bb219043da91b3238a595c22e86ff2dfa3b2a00dc0a5024e01a406b8143049201148f193c3021e25ac00d9311012e27e4500861d13f9011601a804523b646cc3da87b9105a229c93d8092808b035c01a850b278245f4066403f81824f040664007817a01fc2d18019007e00e409b803513fe016c0898529022a038405d9295000e008437f958515a611741d7882910461f84416804501e20214075802b26b6447402c4045806a194c097402b803214a494a811501c205bc1a88379022600e40968adb0282030c944809119b606344cb802a804300642949295022a03840b7835106f2044c01c84072dce583cb8b8adb02820fcc1ff80c3055e024406581d32dc24dfa003c0190a524a5408a80e102de0d441bc811313fe101c2d180e501b2023c03d96ed08ea208c416937526b602a40228007113e49240a0802101b64dfa02dc8a101bd00fe05e807f013201a42d18019022614a408a88a1010a00fc02d804a807f045400c89ff01ca02e402c803f01e203cc2948113080e53248d987b908ba229cb73956b09920494b65925f0e3249b480780af091e12140be81050a622c8202dc12b00b501fe0a1807f017a27fc07280f70032033c001848d015101fe03f88a1017901fe06880690072039c9b9803500b201fc8d987bd0f721eec22e87f9104e1f5c19685430236074412c807f0f761f5c3de8815049200648079263020e0da413c830706120b6437f93c3277a02bc12580848237117400c84072616012c29381252d96403c057855b04965aa432380850236205c03640d1a656477204fc0a7013e07fc068413b81de00f4346403b807a5e9c01d4139803227f431d864701d604cc03d41298586464c094402780320f4c013400b8032002c054406f83fe01ba09bc09900ab0064294811300aa0a94155811501c249240b781bd043e0502002c07b000a023a063c08900ba01cc9d880c6826b00641e982a505420ab40d94133917201a40168127014a017c04a9635026200ec0cf805080bf01cc04497a700b900561f98015076a017a098d65325f206c2093c88f003101de089805d0a3600b403981b10f5e1edc03b830b166a01f2088c5d90221049629394c2824727245fb84030a761662090cbbd2aa22cda08ec409021b149c38e810c822f0124ad38bc48227075400c41118be64712086d4c9235e1ee41fe88270cde182a002c005019d042e31d863d00c901861e783d300c25a847db410984e62b3a081c7272e250006000854081f700044d240f9800231ba07ac00118d503ce0008c6c81e3000463840ef80023192076c0011c7d03ae0008ea681cf000474d40e580023a1a06fc0011ca103660008c5281ab000471740d3800238c2068c0011c79033e0008e2c819b000471940c9800238aa063c0011c7103060008e36817f000463440bd800239b205bc00118b902d60008e548167000472240b18002391a057c0011c7502b60008eba8153000474440a780023b22052c0011cf1028e0008e528143000474f409f80023a7204dc0011ce902660008e42812b0004737409380023a8a047c0011d0502360008e4c81170004739408980023ada043c0011d2d02160008eb88103000475e407b800239fa039c0011d4901c60008e4880df0004755406d80023b12035c0011cf501a60008d8480cf0004760406580023b0a030c0011d3101760008e4e80b3000473140518002) (q (ReplayFast.packedGroup 5 0x46545d8400b800a006400383d3015600bc00484d3000a006400383d30072000404a847517961b1c23f80c52b4e00c4ba0829b054e045c293965d22c25292004c0050032001c1e992390115000e00c800100060012003c069024e022c13e8094800b00240008019111e0014130844b0a52149c003805f00ce01340638069005e0112003c019000a112c293800104c2002c04a80a500d6162c321801117b9001600c80130a52223c04a8009075a0f6c00a8457000a001c220800d001e002c00080c70d96005c26186990c1a078405240178072006444780bb141d001e19d8000800b002400a8001000a046439488a903dd001600c80130a52223c04a8009075a0f6c00a8457087e1414006800b000200d4007844101064db43da882d000e031caf586cb000a032406080d504320cdc1b685a5024100162208009012a000406395eb0d96522c021900b04320db4090865d0009001e416809500ba02347659381093a5b8c05285d7000d0056ae7800880270024006800b0032223c0008329025201aa006c001023a0062005c009075a000400c840900160f6c08680568017006400084090896111c29383f52f79002600480bd0002006420491f500d2049c00585290a4e04cc01492ed002a0034007839d02be004a006c00d08d6000408c87291605005601d80948027003c1ce856a801749dc00c80010812002c00a84488017000495f8563003247d4052812700d2003412f809508121c4438e872925da002c24c84a324da04ec0b3803280170c2c093915d0252003a004c0190016223c00c84290002178c204825f257e158ca56800d24da100c00f807917b611ac020802300a6005c293827b040a071408c800f001224da007c095010203b405a8c5720250036235801923ea010413b827105460a54b4d94cd01d1002e00085e3003210a400591fd0162145c28580a10212021a005c0190852000420485e30046034c0058d75010d002e04a801908ea4f248fe80b0800f106c23a882d101a0762001c8b90179000600c800123ea56ac034802d000e049c05280470006002c02f80d7026218ec09c809329e658548f18a25023e00fa005c003008e000400c91f5000e0294093806924ee56ac202807100ba0234005863b002600742c58499016a135c29380630245000e00080470006084400c8007014a56ac294915d0932002c05b8073160e1f7c027400b800200648fa8007014a011c2ec812700d256ac071941b0111001e00c970d0002006401480950132000400c91f500d200b423597a703621ebc3db807d01fe040404e400380024afc2a1801923ea56ac03491db0f7a1ee428088a70006) (ReplayFast.packedGroup 1 0x50032000420480072212001400c800707a6000445c85a3012a000c00484d30016013423a80a90dde028c08e80a7013e0dbc8f193cb14a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35467 : (runProg 6 (evenMask 217) (s35467,get4 s35467 0) p35467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h36 h38 h44 h71 h72 h74 h85 h99 h108 h110 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s35467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R (R Z7575 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z1031,(R (R Z4750 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1903 101),Z5854,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2784,Z6845,Z2784,Z2784⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z3826,(R Z7703 u99 99),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u74 Z1345 74),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2224 44),Z6252,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),(R Z7110 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4078,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1513,(R Z5099 u22 22),Z1513,Z1513⟩,⟨Z2433,(R Z6460 u99 99),Z2433,Z2433⟩,⟨Z3160,Z7341,Z3160,Z3160⟩⟩,⟨⟨(R Z878 u85 85),(R Z4456 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1641,(R (R Z5467 u22 22) u36 36),Z1641,Z1641⟩,⟨Z2590,(R Z6733 u71 71),Z2590,Z2590⟩,⟨Z3290,Z7448,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7596 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4776 u8 8) u72 72),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z5978 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,Z6877,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z496 74),Z3874,Z7762,(R u74 Z496 74)⟩,⟨(R u91 Z1384 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6317,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u57 Z2955 57),(R (R Z7137 u71 71) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z729,(R Z4174 u120 120),Z729,Z729⟩,⟨Z1540,Z5165,Z1540,Z1540⟩,⟨Z2469,Z6539,Z2469,Z2469⟩,⟨(R u110 Z3200 110),(R Z7367 u99 99),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z926,Z4544,Z926,Z926⟩,⟨Z1658,(R (R Z5547 u36 36) u120 120),Z1658,Z1658⟩,⟨(R Z2646 u99 99),(R Z6770 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨(R Z3316 u120 120),Z7481,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3689,(R (R Z7627 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R (R Z4801 u8 8) u22 22) u72 72),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2048,Z6013,Z2048,Z2048⟩,⟨Z2863,(R Z7068 u71 71),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3986 u8 8) u72 72),(R Z7791 u99 99),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R (R Z4962 u22 22) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2369 110),Z6369,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7168 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4272,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1559 27),(R Z5211 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,(R Z6571 u99 99),Z2537,Z2537⟩,⟨Z3247,(R (R Z7398 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u91 Z970 91),(R Z4636 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,(R Z5749 u120 120),Z1763,Z1763⟩,⟨Z2682,Z6794,Z2682,Z2682⟩,⟨Z3382,(R Z7503 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3780,(R Z7657 u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1249 u120 120),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2131 44),(R Z6138 u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2879,(R Z7090 u71 71),Z2879,Z2879⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4020 u8 8) u72 72),Z7847,(R u74 Z602 74)⟩,⟨Z1476,(R Z5051 u120 120),Z1476,Z1476⟩,⟨Z2395,(R (R Z6418 u21 21) u85 85),Z2395,Z2395⟩,⟨(R u57 Z3106 57),(R (R Z7320 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z810,(R Z4342 u22 22),Z810,Z810⟩,⟨Z1603,Z5405,Z1603,Z1603⟩,⟨Z2571,Z6624,Z2571,Z2571⟩,⟨Z3272,(R (R Z7421 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨Z1011,(R Z4696 u120 120),Z1011,Z1011⟩,⟨(R u37 Z1880 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),(R (R Z6816 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3495,(R Z7538 u99 99),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R (R Z7580 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1035,(R (R Z4754 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1934 101),(R Z5865 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2798,(R Z6851 u99 99),Z2798,Z2798⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3833,(R Z7737 u99 99),(R (R Z323 u5 5) u8 8)⟩,⟨(R u74 Z1352 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2230 44),Z6280,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),(R Z7116 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4106 u120 120),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1526 u22 22),Z5137,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2441 44),Z6477,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3181 u46 46),Z7350,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z906 u22 22),Z4488,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1646,(R (R Z5477 u22 22) u120 120),Z1646,Z1646⟩,⟨Z2594,(R (R Z6739 u71 71) u99 99),Z2594,Z2594⟩,⟨Z3296,Z7452,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u65 Z33 65)⟩,⟨Z1148,(R (R Z4782 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1987 101),Z5990,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2831,Z6883,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z500 74),Z3881,Z7766,(R u74 Z500 74)⟩,⟨(R u91 Z1389 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z6336,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R (R Z7143 u71 71) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4182,Z742,Z742⟩,⟨Z1544,Z5175,Z1544,Z1544⟩,⟨(R u110 Z2476 110),Z6551,(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨(R u110 Z3204 110),Z7373,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z931,(R Z4564 u36 36),Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5648 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2651,Z6777,Z2651,Z2651⟩,⟨Z3339,Z7488,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R (R Z7632 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z1201,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1201,Z1201⟩,⟨(R (R Z2061 u72 72) u120 120),Z6028,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨Z2867,(R (R Z7073 u71 71) u99 99),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3994 u8 8) u72 72),(R Z7795 u99 99),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R Z5014 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2377 110),Z6386,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3052,(R Z7172 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z781,Z4296,Z781,Z781⟩,⟨(R u27 Z1571 27),(R Z5276 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2553,(R Z6586 u99 99),Z2553,Z2553⟩,⟨Z3259,Z7406,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z979 91),(R Z4658 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1789 u36 36),(R Z5763 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2689,Z6801,Z2689,Z2689⟩,⟨Z3388,Z7512,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3787,Z7664,Z181⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 Z2160 110),(R Z6156 u71 71),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 Z2915 57),(R (R (R Z7095 u21 21) u71 71) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4028 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),Z5067,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R (R Z6434 u21 21) u85 85),Z2404,Z2404⟩,⟨(R u57 Z3118 57),(R (R Z7324 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z819,(R (R Z4356 u22 22) u120 120),Z819,Z819⟩,⟨Z1620,(R Z5431 u22 22),Z1620,Z1620⟩,⟨Z2578,Z6675,Z2578,Z2578⟩,⟨Z3276,Z7426,Z3276,Z3276⟩⟩,⟨⟨Z1015,(R Z4710 u120 120),Z1015,Z1015⟩,⟨(R u101 Z1890 101),Z5793,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),Z6821,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3536,Z7545,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7586 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1039,(R (R Z4761 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1958,Z5872,Z1958,Z1958⟩,⟨(R Z2803 u120 120),Z6858,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3858,Z7743,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1371 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2239 44),(R (R Z6300 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),(R Z7124 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4126,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1530,Z5147,Z1530,Z1530⟩,⟨Z2445,Z6484,Z2445,Z2445⟩,⟨(R u110 Z3192 110),Z7357,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z914,(R Z4514 u36 36),Z914,Z914⟩,⟨Z1650,(R (R Z5490 u22 22) u120 120),Z1650,Z1650⟩,⟨Z2616,(R Z6745 u71 71),Z2616,Z2616⟩,⟨Z3303,(R Z7458 u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R (R Z7608 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z4788 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2019,Z5997,Z2019,Z2019⟩,⟨(R Z2854 u120 120),(R Z7058 u71 71),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z507 74),Z3886,(R Z7772 u99 99),(R u74 Z507 74)⟩,⟨(R u91 Z1393 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z6353,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),(R Z7149 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,(R Z4240 u120 120),Z754,Z754⟩,⟨Z1548,Z5182,Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z6555,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7388,Z3233,Z3233⟩⟩,⟨⟨Z935,(R (R Z4576 u36 36) u120 120),Z935,Z935⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5709 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,(R Z6784 u99 99),Z2658,Z2658⟩,⟨Z3353,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3752,Z7647,(R u1 Z104 1)⟩,⟨Z1219,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1219,Z1219⟩,⟨(R u57 Z2070 57),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2871,(R Z7079 u71 71),Z2871,Z2871⟩⟩,⟨⟨Z560,(R (R Z4002 u8 8) u72 72),Z7812,Z560⟩,⟨(R u91 Z1427 91),Z5021,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2381 110),(R (R Z6402 u21 21) u85 85),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3089,Z7303,Z3089,Z3089⟩⟩,⟨⟨Z793,Z4312,Z793,Z793⟩,⟨(R u91 Z1585 91),(R Z5374 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R Z6598 u99 99),Z2560,Z2560⟩,⟨Z3264,(R (R Z7411 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z989,Z4668,Z989,Z989⟩,⟨Z1860,(R Z5767 u36 36),Z1860,Z1860⟩,⟨(R Z2696 u120 120),(R (R Z6806 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3465,Z7523,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3811,Z7680,(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4851 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z6160 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R (R (R Z7099 u21 21) u71 71) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,Z5083,Z1500,Z1500⟩,⟨Z2415,(R (R Z6441 u21 21) u85 85),Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z826,(R Z4368 u22 22),Z826,Z826⟩,⟨Z1627,(R Z5452 u22 22),Z1627,Z1627⟩,⟨Z2582,Z6684,Z2582,Z2582⟩,⟨Z3280,Z7432,Z3280,Z3280⟩⟩,⟨⟨Z1021,Z4724,Z1021,Z1021⟩,⟨(R u101 Z1894 101),Z5822,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2754,Z6827,Z2754,Z2754⟩,⟨Z3542,Z7565,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R (R Z7592 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1134,(R (R Z4767 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1962 37),Z5971,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z6862,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z447 65),Z3862,Z7747,(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6312,Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R Z7133 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4156,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨Z1535,(R Z5156 u36 36),Z1535,Z1535⟩,⟨Z2455,Z6520,Z2455,Z2455⟩,⟨(R u110 Z3196 110),Z7361,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z921,Z4528,Z921,Z921⟩,⟨Z1654,(R (R Z5503 u22 22) u120 120),Z1654,Z1654⟩,⟨(R Z2641 u99 99),(R (R Z6766 u21 21) u85 85),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨(R Z3312 u120 120),Z7465,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3661,(R (R Z7623 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1181,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1181,Z1181⟩,⟨(R (R Z2035 u8 8) u38 38),Z6009,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2858,(R Z7064 u71 71),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3978 u8 8) u72 72),(R Z7787 u99 99),(R u74 Z511 74)⟩,⟨(R u27 Z1398 27),Z4914,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2361 110),Z6363,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7164 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4252,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1552,(R Z5188 u120 120),Z1552,Z1552⟩,⟨(R u121 Z2523 121),Z6564,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3240,Z7392,Z3240,Z3240⟩⟩,⟨⟨(R u27 Z945 27),(R Z4606 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,Z5737,Z1755,Z1755⟩,⟨Z2675,Z6790,Z2675,Z2675⟩,⟨Z3375,(R (R Z7498 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7651,Z141⟩,⟨Z1228,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1228,Z1228⟩,⟨(R u121 Z2106 121),(R Z6132 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2875,(R Z7083 u71 71),Z2875,Z2875⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7843,(R u44 Z585 44)⟩,⟨Z1447,(R Z5032 u120 120),Z1447,Z1447⟩,⟨Z2386,(R (R Z6412 u21 21) u85 85),Z2386,Z2386⟩,⟨(R Z3101 u108 108),Z7310,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4326 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R Z5379 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2565,Z6614,Z2565,Z2565⟩,⟨Z3268,(R (R Z7415 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨Z1001,(R Z4680 u120 120),Z1001,Z1001⟩,⟨(R Z1867 u99 99),(R (R Z5775 u36 36) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u37 Z2703 37),(R (R Z6810 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3475,Z7530,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3820,(R Z7688 u99 99),(R Z193 u72 72)⟩,⟨Z1307,(R (R Z4857 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6168 u71 71),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,(R (R Z4044 u8 8) u72 72),Z668,Z668⟩,⟨Z1506,(R Z5089 u22 22),Z1506,Z1506⟩,⟨Z2429,(R (R Z6448 u21 21) u85 85),Z2429,Z2429⟩,⟨(R u121 Z3149 121),Z7335,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4412,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1634,(R Z5461 u22 22),Z1634,Z1634⟩,⟨Z2586,Z6694,Z2586,Z2586⟩,⟨Z3284,Z7441,Z3284,Z3284⟩⟩,⟨⟨Z1027,(R (R Z4737 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1898 101),(R Z5849 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6839 u99 99),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3550,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R (R Z7577 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z4751 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1904 101),(R Z5857 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2788,Z6846,Z2788,Z2788⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z3828,Z7728,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u74 Z1347 74),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2226 44),Z6255,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),(R Z7113 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,Z4092,Z674,Z674⟩,⟨Z1516,Z5113,Z1516,Z1516⟩,⟨Z2434,Z6464,Z2434,Z2434⟩,⟨Z3173,Z7343,Z3173,Z3173⟩⟩,⟨⟨Z883,Z4460,Z883,Z883⟩,⟨Z1642,(R (R (R Z5469 u22 22) u36 36) u120 120),Z1642,Z1642⟩,⟨Z2591,(R Z6734 u71 71),Z2591,Z2591⟩,⟨Z3291,Z7449,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R (R Z7597 u21 21) u85 85) u99 99),(R u65 Z30 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4777 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z5980 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,Z6878,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z497 74),Z3875,Z7763,(R u74 Z497 74)⟩,⟨(R u91 Z1385 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6319,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u57 Z2956 57),(R (R Z7140 u71 71) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z733,(R Z4176 u120 120),Z733,Z733⟩,⟨Z1541,Z5169,Z1541,Z1541⟩,⟨Z2470,Z6540,Z2470,Z2470⟩,⟨(R u110 Z3201 110),(R Z7368 u99 99),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z927,Z4548,Z927,Z927⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5581 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,Z6771,Z2647,Z2647⟩,⟨Z3317,Z7483,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R (R Z7628 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z4802 u8 8) u22 22) u72 72),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2058 u120 120),Z6015,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2864,(R (R (R Z7069 u21 21) u71 71) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3988 u8 8) u72 72),(R Z7792 u99 99),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),(R Z4963 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2371 110),Z6370,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7169 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,(R Z4274 u36 36),Z777,Z777⟩,⟨(R u27 Z1560 27),(R Z5215 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R Z6572 u99 99),Z2541,Z2541⟩,⟨Z3251,Z7399,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z971 91),Z4640,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1786 u36 36),Z5750,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2683,Z6796,Z2683,Z2683⟩,⟨Z3384,Z7504,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z175,Z3783,(R Z7658 u99 99),Z175⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z4834 u8 8) u72 72) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u110 Z2148 110),(R Z6140 u71 71),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z2881,(R Z7092 u71 71),Z2881,Z2881⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4022 u8 8) u72 72),Z7848,(R u74 Z603 74)⟩,⟨Z1477,Z5062,Z1477,Z1477⟩,⟨Z2398,(R (R Z6420 u21 21) u85 85),Z2398,Z2398⟩,⟨(R u57 Z3111 57),(R (R Z7321 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z813,(R Z4344 u22 22),Z813,Z813⟩,⟨Z1606,(R Z5408 u120 120),Z1606,Z1606⟩,⟨Z2573,Z6626,Z2573,Z2573⟩,⟨Z3273,(R (R Z7422 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨Z1012,Z4700,Z1012,Z1012⟩,⟨(R u37 Z1885 37),(R (R Z5784 u36 36) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),(R (R Z6817 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3508,Z7541,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R Z7583 u21 21) u85 85),(R (R u1 Z18 1) u5 5)⟩,⟨Z1036,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5869 u120 120),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R Z2800 u120 120),(R Z6852 u99 99),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3835,(R Z7738 u99 99),(R (R Z324 u5 5) u8 8)⟩,⟨(R u74 Z1353 74),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2233 44),Z6296,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),(R Z7118 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u110 Z701 110),(R Z4108 u120 120),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1527,(R Z5138 u36 36),Z1527,Z1527⟩,⟨(R u44 Z2442 44),Z6478,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3186,Z7351,Z3186,Z3186⟩⟩,⟨⟨Z910,(R Z4500 u120 120),Z910,Z910⟩,⟨Z1647,(R Z5478 u22 22),Z1647,Z1647⟩,⟨Z2600,(R Z6740 u71 71),Z2600,Z2600⟩,⟨Z3297,(R Z7453 u99 99),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z4783 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1998 101),Z5992,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2849,(R Z7054 u71 71),Z2849,Z2849⟩⟩,⟨⟨(R u74 Z501 74),Z3882,Z7767,(R u74 Z501 74)⟩,⟨(R u91 Z1390 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z6346,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),(R (R Z7144 u71 71) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,Z4184,Z747,Z747⟩,⟨Z1545,Z5177,Z1545,Z1545⟩,⟨(R u110 Z2477 110),Z6552,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3206,Z7374,Z3206,Z3206⟩⟩,⟨⟨Z932,(R Z4568 u36 36),Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5659 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2652,Z6779,Z2652,Z2652⟩,⟨Z3341,(R (R Z7489 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3727,Z7633,(R u1 Z99 1)⟩,⟨Z1206,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1206,Z1206⟩,⟨(R (R Z2062 u72 72) u120 120),(R Z6112 u71 71),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨Z2868,(R Z7074 u71 71),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3996 u8 8) u72 72),Z7808,(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R Z5016 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2378 110),Z6390,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u44 Z3069 44),(R (R Z7294 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z783,(R Z4300 u120 120),Z783,Z783⟩,⟨(R u27 Z1572 27),(R (R Z5323 u22 22) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2554,(R Z6587 u99 99),Z2554,Z2554⟩,⟨Z3260,Z7408,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z980 91),(R Z4660 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R (R Z5764 u36 36) u120 120),Z1791,Z1791⟩,⟨Z2693,Z6803,Z2693,Z2693⟩,⟨Z3390,(R Z7513 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z182,Z3789,Z7665,Z182⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u74 Z2161 74) 110),(R Z6157 u71 71),(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u57 Z2916 57),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z618,(R (R Z4030 u8 8) u72 72),Z618,Z618⟩,⟨Z1496,Z5072,Z1496,Z1496⟩,⟨Z2406,(R (R Z6435 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u121 Z3132 121),(R (R Z7327 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z822,(R Z4358 u22 22),Z822,Z822⟩,⟨Z1621,(R Z5432 u22 22),Z1621,Z1621⟩,⟨Z2579,Z6676,Z2579,Z2579⟩,⟨Z3277,Z7429,Z3277,Z3277⟩⟩,⟨⟨Z1016,(R Z4712 u120 120),Z1016,Z1016⟩,⟨(R u101 Z1891 101),Z5799,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z6824,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3538,Z7558,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R (R Z7587 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1040,(R (R Z4762 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1959 37),(R Z5958 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2804,Z6859,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3859,Z7744,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1377 27),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2242 44),Z6309,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2948 57),(R (R Z7128 u71 71) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4150 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1531,(R Z5151 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2452 44),Z6488,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3193,Z7358,Z3193,Z3193⟩⟩,⟨⟨Z916,Z4520,Z916,Z916⟩,⟨Z1651,(R Z5491 u22 22),Z1651,Z1651⟩,⟨Z2618,(R Z6746 u71 71),Z2618,Z2618⟩,⟨Z3306,(R Z7460 u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3647,(R (R Z7609 u21 21) u85 85),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1168,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R (R Z2032 u36 36) u38 38),Z5998,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2855 u120 120),(R (R Z7059 u71 71) u99 99),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3891,(R Z7773 u99 99),(R u74 Z508 74)⟩,⟨Z1394,(R (R Z4902 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u110 Z2356 110),Z6355,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z2980 121),(R Z7150 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z757,Z4242,Z757,Z757⟩,⟨Z1549,(R Z5183 u120 120),Z1549,Z1549⟩,⟨(R u57 Z2499 57),Z6556,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3234,Z7389,Z3234,Z3234⟩⟩,⟨⟨Z936,(R Z4578 u36 36),Z936,Z936⟩,⟨(R Z1737 u38 38),(R (R Z5713 u36 36) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,⟨Z3359,(R (R Z7493 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3753,Z7648,(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u121 Z2093 121),(R Z6124 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2872,(R Z7080 u71 71),Z2872,Z2872⟩⟩,⟨⟨Z565,(R (R Z4004 u8 8) u72 72),Z7813,Z565⟩,⟨(R u91 Z1428 91),Z5022,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R (R Z6404 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3096,Z7304,Z3096,Z3096⟩⟩,⟨⟨Z796,(R Z4314 u22 22),Z796,Z796⟩,⟨(R u91 Z1586 91),(R Z5376 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2562,(R Z6600 u99 99),Z2562,Z2562⟩,⟨Z3265,(R (R Z7412 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z990,Z4670,Z990,Z990⟩,⟨Z1863,(R (R Z5770 u36 36) u120 120),Z1863,Z1863⟩,⟨(R Z2698 u120 120),(R (R Z6807 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3469,Z7526,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3813,Z7682,(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2172 44),(R Z6162 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2931 121),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z660,(R (R Z4038 u8 8) u72 72),Z660,Z660⟩,⟨Z1501,(R Z5084 u120 120),Z1501,Z1501⟩,⟨Z2417,(R (R Z6442 u21 21) u85 85),Z2417,Z2417⟩,⟨(R u121 Z3142 121),(R (R Z7331 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4380,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1628,(R (R Z5454 u22 22) u36 36),Z1628,Z1628⟩,⟨Z2583,Z6686,Z2583,Z2583⟩,⟨Z3281,Z7434,Z3281,Z3281⟩⟩,⟨⟨Z1022,Z4726,Z1022,Z1022⟩,⟨(R u101 Z1895 101),(R Z5824 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,Z6829,Z2758,Z2758⟩,⟨Z3543,Z7566,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z7593 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1136,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z5973,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z6874,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7759,(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R Z6313 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2952 57),(R Z7134 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨Z1537,Z5159,Z1537,Z1537⟩,⟨(R u110 Z2463 110),(R Z6536 u99 99),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3197,(R Z7362 u99 99),Z3197,Z3197⟩⟩,⟨⟨Z922,(R Z4538 u120 120),Z922,Z922⟩,⟨Z1655,(R (R Z5504 u22 22) u120 120),Z1655,Z1655⟩,⟨Z2642,Z6767,Z2642,Z2642⟩,⟨Z3313,Z7467,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R (R Z7624 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1183,(R (R Z4796 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2036 u8 8) u36 36),Z6010,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2860,(R Z7065 u71 71),Z2860,Z2860⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3980 u8 8) u72 72),(R Z7788 u99 99),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R Z4917 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2366 110),Z6364,(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7165 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4254 u22 22),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1553,(R Z5189 u120 120),Z1553,Z1553⟩,⟨(R u121 Z2525 121),Z6568,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3241,Z7393,Z3241,Z3241⟩⟩,⟨⟨(R u27 Z954 27),(R Z4608 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,(R Z5739 u120 120),Z1760,Z1760⟩,⟨Z2676,Z6791,Z2676,Z2676⟩,⟨Z3376,(R (R Z7499 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3763,(R Z7652 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z1229,(R (R Z4825 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2112,(R (R Z6134 u71 71) u99 99),Z2112,Z2112⟩,⟨Z2876,(R Z7085 u71 71),Z2876,Z2876⟩⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7844,(R u74 Z592 74)⟩,⟨(R Z1469 u21 21),Z5033,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2388,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2388,Z2388⟩,⟨(R Z3102 u108 108),(R Z7311 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4328 u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5393 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2567,Z6616,Z2567,Z2567⟩,⟨Z3269,(R (R Z7418 u21 21) u85 85),Z3269,Z3269⟩⟩,⟨⟨Z1002,Z4684,Z1002,Z1002⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5776 u36 36),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u37 Z2706 37),(R (R Z6813 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3477,(R Z7531 u99 99),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,Z7693,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,(R (R Z4858 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2219 u108 108),(R (R Z6242 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),(R (R (R Z7106 u21 21) u71 71) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z669,(R (R Z4046 u8 8) u72 72),Z669,Z669⟩,⟨Z1507,(R Z5090 u22 22),Z1507,Z1507⟩,⟨Z2430,Z6454,Z2430,Z2430⟩,⟨(R u121 Z3150 121),Z7338,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4416,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,(R Z5462 u22 22),Z1635,Z1635⟩,⟨Z2587,Z6695,Z2587,Z2587⟩,⟨Z3285,Z7442,Z3285,Z3285⟩⟩,⟨⟨Z1028,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1899 101),Z5851,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6840,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3551,(R (R Z7570 u21 21) u85 85),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R (R Z7578 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z1033,(R (R Z4752 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1932 101),(R Z5859 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2796,Z6847,Z2796,Z2796⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3829,(R Z7733 u99 99),(R (R Z321 u5 5) u8 8)⟩,⟨(R u74 Z1350 74),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2227 44),Z6264,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),(R Z7114 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4094,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1519,Z5132,Z1519,Z1519⟩,⟨Z2435,Z6474,Z2435,Z2435⟩,⟨(R Z3179 u46 46),(R Z7344 u99 99),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z898,Z4464,Z898,Z898⟩,⟨Z1643,(R (R Z5470 u22 22) u36 36),Z1643,Z1643⟩,⟨Z2592,(R (R (R Z6735 u21 21) u71 71) u85 85),Z2592,Z2592⟩,⟨Z3293,Z7450,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u65 Z31 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R (R Z4780 u8 8) u72 72) u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1974 37),Z5982,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,Z6879,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z498 74),Z3879,Z7764,(R u74 Z498 74)⟩,⟨(R u91 Z1387 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6333,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2973 121),(R (R Z7141 u71 71) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,Z4178,Z737,Z737⟩,⟨Z1542,Z5171,Z1542,Z1542⟩,⟨Z2471,Z6549,Z2471,Z2471⟩,⟨Z3202,(R Z7369 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z929,Z4550,Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5582 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2648,Z6774,Z2648,Z2648⟩,⟨Z3322,Z7485,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R (R Z7629 u21 21) u85 85),Z88⟩,⟨(R Z1199 u71 71),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2059 u72 72),Z6020,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2865,(R Z7070 u71 71),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z3990 u8 8) u22 22) u72 72),(R Z7793 u99 99),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z5005,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2374 110),Z6371,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7170 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z778,Z4288,Z778,Z778⟩,⟨(R u27 Z1565 27),(R Z5269 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,(R Z6584 u99 99),Z2547,Z2547⟩,⟨Z3257,Z7400,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1787 u36 36),(R (R Z5757 u36 36) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R Z6797 u99 99),Z2687,Z2687⟩,⟨Z3385,Z7507,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z176,Z3784,Z7662,Z176⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4836 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u110 (R u74 Z2150 74) 110),(R Z6150 u71 71),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨Z2884,(R Z7093 u71 71),Z2884,Z2884⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4024 u8 8) u72 72),Z7849,(R u74 Z605 74)⟩,⟨Z1483,Z5065,Z1483,Z1483⟩,⟨Z2401,(R (R Z6432 u21 21) u85 85),Z2401,Z2401⟩,⟨(R u57 Z3112 57),(R (R Z7322 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z815,(R Z4348 u22 22),Z815,Z815⟩,⟨Z1615,Z5409,Z1615,Z1615⟩,⟨Z2574,Z6628,Z2574,Z2574⟩,⟨Z3274,Z7424,Z3274,Z3274⟩⟩,⟨⟨Z1013,Z4704,Z1013,Z1013⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5789,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6819,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3509,Z7543,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R (R Z7584 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z1037,(R (R Z4759 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1937 101),(R Z5870 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2801 u120 120),(R Z6853 u99 99),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3839,(R Z7739 u99 99),(R Z326 u5 5)⟩,⟨Z1355,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2235 44),(R (R Z6297 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),(R (R Z7119 u71 71) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4112,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1528,Z5141,Z1528,Z1528⟩,⟨Z2443,Z6479,Z2443,Z2443⟩,⟨(R u110 Z3187 110),(R Z7353 u99 99),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z911,Z4504,Z911,Z911⟩,⟨Z1648,(R Z5482 u22 22),Z1648,Z1648⟩,⟨Z2604,(R Z6743 u71 71),Z2604,Z2604⟩,⟨Z3300,(R Z7456 u99 99),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R (R (R Z7604 u21 21) u85 85) u99 99),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1156,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1156,Z1156⟩,⟨(R (R Z2009 u71 71) u99 99),(R Z5994 u99 99),(R (R Z2009 u71 71) u99 99),(R (R Z2009 u71 71) u99 99)⟩,⟨Z2850,(R Z7056 u71 71),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z503 74),Z3883,Z7768,(R u74 Z503 74)⟩,⟨(R u91 Z1391 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z6348,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),(R Z7147 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,Z4210,Z751,Z751⟩,⟨Z1546,Z5180,Z1546,Z1546⟩,⟨Z2481,Z6553,Z2481,Z2481⟩,⟨Z3211,Z7375,Z3211,Z3211⟩⟩,⟨⟨Z933,(R Z4572 u36 36),Z933,Z933⟩,⟨Z1712,(R (R Z5668 u36 36) u120 120),Z1712,Z1712⟩,⟨Z2654,(R (R Z6780 u21 21) u85 85),Z2654,Z2654⟩,⟨Z3351,(R (R Z7490 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R Z7643 u99 99),(R u1 Z100 1)⟩,⟨Z1208,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z1208,Z1208⟩,⟨(R (R Z2063 u72 72) u120 120),(R Z6114 u71 71),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2869,(R Z7077 u71 71),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3998 u8 8) u72 72),Z7809,(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R (R Z5017 u36 36) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2379 110),Z6392,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u44 Z3072 44),Z7297,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z784,Z4304,Z784,Z784⟩,⟨(R u91 Z1580 91),Z5360,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2557,(R Z6588 u99 99),Z2557,Z2557⟩,⟨Z3262,Z7409,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z982 91),Z4662,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1856,(R Z5765 u36 36),Z1856,Z1856⟩,⟨(R Z2694 u120 120),Z6804,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3441,Z7517,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3792,Z7678,Z187⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 (R u74 Z2162 74) 110),(R Z6158 u71 71),(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u57 Z2923 57),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,(R (R Z4032 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1498 u85 85),(R Z5078 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2407,(R (R Z6436 u21 21) u85 85),Z2407,Z2407⟩,⟨(R u121 Z3136 121),(R (R Z7328 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4360 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1622,(R Z5441 u22 22),Z1622,Z1622⟩,⟨Z2580,Z6680,Z2580,Z2580⟩,⟨Z3278,Z7430,Z3278,Z3278⟩⟩,⟨⟨Z1018,(R Z4716 u120 120),Z1018,Z1018⟩,⟨(R u101 Z1892 101),(R Z5811 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2748 u85 85),Z6825,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3539,Z7559,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R (R (R Z7588 u21 21) u85 85) u99 99),(R u65 Z23 65)⟩,⟨Z1041,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1041,Z1041⟩,⟨(R u37 Z1960 37),(R Z5960 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2805 u120 120),Z6860,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3860,Z7745,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1378 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6310,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z2949 57),(R Z7129 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R Z4152 u36 36),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1533,(R Z5154 u36 36),Z1533,Z1533⟩,⟨(R u44 Z2453 44),Z6494,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u110 Z3194 110),Z7359,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z918,Z4524,Z918,Z918⟩,⟨Z1652,(R Z5493 u22 22),Z1652,Z1652⟩,⟨Z2621,(R Z6747 u71 71),Z2621,Z2621⟩,⟨Z3309,Z7463,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3649,(R (R Z7610 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1170 u21 21),(R (R Z4793 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5999,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2856 u120 120),(R Z7060 u71 71),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z3974 u8 8) u72 72),(R Z7774 u99 99),(R u74 Z509 74)⟩,⟨(R u27 Z1395 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2358 110),Z6361,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 Z2981 121),(R Z7151 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4246,Z760,Z760⟩,⟨Z1550,Z5184,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6560,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3236,Z7390,Z3236,Z3236⟩⟩,⟨⟨(R u27 Z938 27),(R Z4584 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1752,(R Z5716 u36 36),Z1752,Z1752⟩,⟨Z2662,Z6788,Z2662,Z2662⟩,⟨Z3372,(R (R Z7496 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,Z7649,(R u65 Z117 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4815 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u121 Z2096 121),(R Z6126 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2873,(R Z7081 u71 71),Z2873,Z2873⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4006 u8 8) u72 72),Z7814,(R u44 Z574 44)⟩,⟨(R u91 Z1429 91),Z5026,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2383,(R (R Z6406 u21 21) u85 85),Z2383,Z2383⟩,⟨(R Z3099 u108 108),(R (R Z7307 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4316 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R Z5377 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2563,Z6609,Z2563,Z2563⟩,⟨Z3266,(R (R Z7413 u21 21) u85 85),Z3266,Z3266⟩⟩,⟨⟨Z995,Z4672,Z995,Z995⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5771 u36 36),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2699 u120 120),(R (R Z6808 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3470,Z7528,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z191,Z3816,Z7683,Z191⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2175 44),(R Z6164 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),(R (R (R Z7103 u21 21) u71 71) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,(R (R Z4040 u8 8) u72 72),Z665,Z665⟩,⟨Z1503,Z5085,Z1503,Z1503⟩,⟨Z2418,(R (R Z6444 u21 21) u85 85),Z2418,Z2418⟩,⟨(R u121 Z3143 121),Z7333,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4404,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1629,(R Z5456 u22 22),Z1629,Z1629⟩,⟨Z2584,Z6690,Z2584,Z2584⟩,⟨Z3282,(R Z7435 u99 99),Z3282,Z3282⟩⟩,⟨⟨Z1025,Z4728,Z1025,Z1025⟩,⟨(R u101 Z1896 101),(R Z5832 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2764,(R Z6830 u99 99),Z2764,Z2764⟩,⟨Z3545,(R (R Z7567 u21 21) u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7594 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z4773 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1970 37),Z5974,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z6875,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z488 74),Z3866,Z7760,(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R Z6315 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),(R Z7135 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z726,Z4162,Z726,Z726⟩,⟨Z1538,Z5162,Z1538,Z1538⟩,⟨(R u110 Z2464 110),Z6537,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨(R u110 Z3198 110),(R Z7365 u99 99),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z924,(R Z4540 u120 120),Z924,Z924⟩,⟨Z1656,(R (R Z5505 u22 22) u120 120),Z1656,Z1656⟩,⟨(R Z2644 u99 99),Z6768,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨(R Z3314 u120 120),Z7479,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7625 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6011,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2861,(R Z7066 u71 71),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3982 u8 8) u72 72),(R Z7789 u99 99),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z4955 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2367 110),(R Z6366 u99 99),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7166 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4256 u22 22),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1554 27),Z5190,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),(R Z6569 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,Z7395,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1761,(R Z5747 u120 120),Z1761,Z1761⟩,⟨Z2677,Z6792,Z2677,Z2677⟩,⟨Z3378,(R (R Z7500 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3775,(R Z7655 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨Z1232,(R (R Z4826 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2117,(R (R Z6136 u71 71) u99 99),Z2117,Z2117⟩,⟨Z2877,(R (R Z7086 u71 71) u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4016 u8 8) u72 72),Z7845,(R u74 Z593 74)⟩,⟨Z1470,Z5039,Z1470,Z1470⟩,⟨Z2389,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2389,Z2389⟩,⟨(R Z3103 u108 108),Z7312,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4330 u22 22) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5403,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2568,Z6620,Z2568,Z2568⟩,⟨Z3270,(R (R Z7419 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z1005,Z4688,Z1005,Z1005⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5779 u36 36) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u37 Z2708 37),(R (R Z6814 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3489,(R Z7536 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3824,Z7695,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1330 u10 10),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6244 u21 21) u85 85),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),(R Z7108 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z670,(R (R Z4048 u8 8) u72 72),Z670,Z670⟩,⟨Z1510,(R Z5091 u22 22),Z1510,Z1510⟩,⟨Z2431,Z6456,Z2431,Z2431⟩,⟨Z3155,Z7339,Z3155,Z3155⟩⟩,⟨⟨(R u65 Z866 65),Z4420,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,(R (R Z5464 u22 22) u36 36),Z1636,Z1636⟩,⟨Z2588,Z6696,Z2588,Z2588⟩,⟨Z3288,(R Z7444 u99 99),Z3288,Z3288⟩⟩,⟨⟨Z1029,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5852,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6843,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3563,(R (R Z7573 u21 21) u85 85),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u1 Z10 1)⟩,⟨Z1034,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1034,Z1034⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z5863 u120 120),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2797,(R Z6848 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3830,(R Z7736 u99 99),(R (R Z322 u5 5) u8 8)⟩,⟨Z1351,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1351,Z1351⟩,⟨(R u44 Z2229 44),Z6274,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),(R Z7115 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4096,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R Z1521 u22 22),Z5136,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2440 44),Z6476,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3180,Z7349,Z3180,Z3180⟩⟩,⟨⟨(R Z904 u22 22),Z4468,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1644,(R Z5475 u22 22),Z1644,Z1644⟩,⟨Z2593,(R Z6736 u71 71),Z2593,Z2593⟩,⟨Z3294,Z7451,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R (R Z7601 u21 21) u85 85) u99 99),(R u65 Z32 65)⟩,⟨(R Z1147 u70 70),(R (R Z4781 u8 8) u72 72),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1986 101),Z5984,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2830,Z6881,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z499 74),Z3880,Z7765,(R u74 Z499 74)⟩,⟨(R u91 Z1388 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6335,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z2974 121),(R (R Z7142 u71 71) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4180,Z739,Z739⟩,⟨Z1543,(R Z5174 u120 120),Z1543,Z1543⟩,⟨(R u110 Z2475 110),Z6550,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨(R u110 Z3203 110),Z7372,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5594 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2649,Z6776,Z2649,Z2649⟩,⟨Z3327,Z7487,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R (R Z7630 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z4805 u8 8) u22 22) u72 72),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R (R Z2060 u72 72) u120 120),Z6026,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2866,(R Z7072 u71 71),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z7794 u99 99),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R Z5013 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2376 110),Z6372,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7171 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,Z4292,Z780,Z780⟩,⟨(R u27 Z1570 27),(R (R Z5273 u36 36) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2552,(R Z6585 u99 99),Z2552,Z2552⟩,⟨Z3258,Z7403,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1788 u36 36),(R Z5761 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,Z6798,Z2688,Z2688⟩,⟨Z3386,Z7509,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z177,Z3786,Z7663,Z177⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4838 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u74 Z2152 74),(R Z6152 u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2885,(R Z7094 u71 71),Z2885,Z2885⟩⟩,⟨⟨Z608,(R (R Z4026 u8 8) u72 72),Z7850,Z608⟩,⟨(R Z1494 u85 85),Z5066,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,(R (R Z6433 u21 21) u85 85),Z2403,Z2403⟩,⟨(R u57 Z3117 57),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z816,(R Z4352 u22 22),Z816,Z816⟩,⟨Z1618,(R Z5412 u120 120),Z1618,Z1618⟩,⟨Z2577,Z6673,Z2577,Z2577⟩,⟨Z3275,(R Z7425 u99 99),Z3275,Z3275⟩⟩,⟨⟨Z1014,Z4708,Z1014,Z1014⟩,⟨(R u101 Z1889 101),(R Z5792 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),(R Z6820 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3512,Z7544,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7585 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z4760 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5871 u120 120),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R Z2802 u120 120),(R Z6854 u99 99),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z406,Z3854,(R Z7740 u99 99),Z406⟩,⟨(R u27 Z1364 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2236 44),(R (R Z6298 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2946,(R Z7123 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z4124,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1529,(R Z5144 u120 120),Z1529,Z1529⟩,⟨Z2444,Z6480,Z2444,Z2444⟩,⟨Z3188,Z7354,Z3188,Z3188⟩⟩,⟨⟨Z913,Z4512,Z913,Z913⟩,⟨Z1649,(R (R Z5484 u22 22) u120 120),Z1649,Z1649⟩,⟨Z2606,(R Z6744 u71 71),Z2606,Z2606⟩,⟨Z3302,(R Z7457 u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R (R Z7607 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1158,(R (R Z4785 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2011,(R Z5996 u99 99),Z2011,Z2011⟩,⟨(R Z2853 u120 120),(R Z7057 u71 71),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z3884,(R Z7771 u99 99),(R u74 Z506 74)⟩,⟨(R u91 Z1392 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),(R Z7148 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z753,Z4226,Z753,Z753⟩,⟨Z1547,Z5181,Z1547,Z1547⟩,⟨(R Z2486 u108 108),Z6554,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3219,Z7376,Z3219,Z3219⟩⟩,⟨⟨Z934,(R (R Z4574 u36 36) u120 120),Z934,Z934⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5703 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2656,Z6781,Z2656,Z2656⟩,⟨Z3352,(R (R Z7491 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,Z7644,(R u1 Z101 1)⟩,⟨Z1210,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1210,Z1210⟩,⟨(R u57 Z2067 57),(R (R (R Z6117 u21 21) u71 71) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2870,(R Z7078 u71 71),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4000 u8 8) u72 72),Z7810,(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),(R Z5018 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2380 110),Z6394,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3074,Z7299,Z3074,Z3074⟩⟩,⟨⟨Z787,Z4308,Z787,Z787⟩,⟨(R u91 Z1584 91),(R Z5369 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,(R Z6594 u99 99),Z2558,Z2558⟩,⟨Z3263,Z7410,Z3263,Z3263⟩⟩,⟨⟨Z985,Z4664,Z985,Z985⟩,⟨Z1857,(R Z5766 u36 36),Z1857,Z1857⟩,⟨(R Z2695 u120 120),Z6805,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3443,(R Z7522 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3810,Z7679,(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2163 74),(R Z6159 u71 71),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2929 57),(R (R (R (R Z7098 u21 21) u71 71) u85 85) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z622,(R (R (R Z4034 u8 8) u72 72) u120 120),Z622,Z622⟩,⟨(R Z1499 u85 85),Z5082,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,(R (R Z6438 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R (R Z7329 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4364 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1626,(R Z5443 u22 22),Z1626,Z1626⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,⟨Z3279,Z7431,Z3279,Z3279⟩⟩,⟨⟨Z1019,(R Z4720 u120 120),Z1019,Z1019⟩,⟨(R u101 Z1893 101),Z5820,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2753,Z6826,Z2753,Z2753⟩,⟨Z3540,Z7564,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7589 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1132,(R (R Z4765 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z5969,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3861,Z7746,(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6311,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7132 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4154,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1534,(R Z5155 u36 36),Z1534,Z1534⟩,⟨(R u44 Z2454 44),Z6496,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨Z920,Z4526,Z920,Z920⟩,⟨Z1653,(R Z5496 u22 22),Z1653,Z1653⟩,⟨Z2627,Z6765,Z2627,Z2627⟩,⟨(R Z3311 u120 120),Z7464,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z7611 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1173,(R (R Z4794 u8 8) u72 72),Z1173,Z1173⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6000,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2857 u120 120),(R Z7063 u71 71),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z3976 u8 8) u72 72),(R Z7775 u99 99),(R u74 Z510 74)⟩,⟨(R u27 Z1396 27),Z4910,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2359 110),Z6362,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 Z2982 121),(R Z7163 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4250,Z763,Z763⟩,⟨Z1551,(R Z5187 u120 120),Z1551,Z1551⟩,⟨(R u121 Z2519 121),Z6562,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3239,Z7391,Z3239,Z3239⟩⟩,⟨⟨(R u27 Z941 27),(R Z4588 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1754,(R Z5734 u120 120),Z1754,Z1754⟩,⟨Z2665,Z6789,Z2665,Z2665⟩,⟨Z3373,(R (R Z7497 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3756,Z7650,(R (R Z139 u71 71) u99 99)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u121 Z2102 121),(R Z6130 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2874,(R (R (R Z7082 u21 21) u71 71) u85 85),Z2874,Z2874⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4008 u8 8) u72 72),Z7816,(R u44 Z583 44)⟩,⟨(R u91 Z1430 91),Z5029,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2385,(R (R Z6410 u21 21) u85 85),Z2385,Z2385⟩,⟨Z3100,Z7308,Z3100,Z3100⟩⟩,⟨⟨(R Z799 u8 8),(R Z4320 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2564,Z6611,Z2564,Z2564⟩,⟨Z3267,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3267,Z3267⟩⟩,⟨⟨Z1000,Z4676,Z1000,Z1000⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5774 u36 36),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2700,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2700,Z2700⟩,⟨Z3472,Z7529,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3817,Z7685,(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2209,(R Z6166 u71 71),Z2209,Z2209⟩,⟨(R u121 Z2933 121),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,(R (R Z4042 u8 8) u72 72),Z666,Z666⟩,⟨Z1504,Z5086,Z1504,Z1504⟩,⟨Z2427,(R (R Z6446 u21 21) u85 85),Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R Z7334 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4408 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1631,(R (R Z5460 u22 22) u120 120),Z1631,Z1631⟩,⟨Z2585,Z6692,Z2585,Z2585⟩,⟨Z3283,Z7440,Z3283,Z3283⟩⟩,⟨⟨Z1026,Z4732,Z1026,Z1026⟩,⟨(R u101 Z1897 101),(R Z5843 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2774 u38 38),Z6834,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3546,(R (R Z7568 u21 21) u85 85),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7595 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),Z5975,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,Z6876,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z489 74),Z3868,Z7761,(R u74 Z489 74)⟩,⟨(R u91 Z1383 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),(R Z6316 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2954 57),(R Z7136 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z728,Z4164,Z728,Z728⟩,⟨Z1539,Z5163,Z1539,Z1539⟩,⟨(R u110 Z2465 110),Z6538,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3199,(R Z7366 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z925,Z4542,Z925,Z925⟩,⟨Z1657,(R Z5507 u22 22),Z1657,Z1657⟩,⟨(R Z2645 u99 99),Z6769,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨(R Z3315 u120 120),Z7480,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3670,(R (R Z7626 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1196 u85 85),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2042,Z6012,Z2042,Z2042⟩,⟨Z2862,(R Z7067 u71 71),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3984 u8 8) u72 72),(R Z7790 u99 99),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R Z4957 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2368 110),(R Z6368 u99 99),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7167 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4260,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1558 27),Z5192,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),(R Z6570 u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3246,Z7397,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z967 91),Z4624,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R Z5748 u120 120),Z1762,Z1762⟩,⟨Z2681,(R (R Z6793 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3380,Z7502,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3776,(R Z7656 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨Z1238,(R (R Z4827 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2119 44),(R Z6137 u71 71),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2878,(R Z7087 u71 71),Z2878,Z2878⟩⟩,⟨⟨Z596,(R (R Z4018 u8 8) u72 72),Z7846,Z596⟩,⟨(R Z1473 u21 21),(R Z5043 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2392,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2392,Z2392⟩,⟨Z3105,Z7318,Z3105,Z3105⟩⟩,⟨⟨Z809,(R Z4334 u22 22),Z809,Z809⟩,⟨(R u91 Z1598 91),(R Z5404 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2570,Z6622,Z2570,Z2570⟩,⟨Z3271,(R (R Z7420 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z1008,Z4692,Z1008,Z1008⟩,⟨(R Z1870 u108 108),(R Z5780 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 Z2712 37),(R (R Z6815 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3491,(R Z7537 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z3825,(R Z7701 u99 99),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R Z1331 u10 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6250,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7109 u71 71) u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4054,Z671,Z671⟩,⟨Z1512,(R (R Z5092 u22 22) u36 36),Z1512,Z1512⟩,⟨Z2432,(R Z6458 u99 99),Z2432,Z2432⟩,⟨Z3158,Z7340,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z872 65),Z4444,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,(R (R Z5465 u22 22) u36 36),Z1640,Z1640⟩,⟨Z2589,Z6700,Z2589,Z2589⟩,⟨Z3289,Z7445,Z3289,Z3289⟩⟩,⟨⟨Z1030,(R (R Z4748 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1902 101),(R Z5853 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6844,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3564,(R (R Z7574 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35467 ok35467)
