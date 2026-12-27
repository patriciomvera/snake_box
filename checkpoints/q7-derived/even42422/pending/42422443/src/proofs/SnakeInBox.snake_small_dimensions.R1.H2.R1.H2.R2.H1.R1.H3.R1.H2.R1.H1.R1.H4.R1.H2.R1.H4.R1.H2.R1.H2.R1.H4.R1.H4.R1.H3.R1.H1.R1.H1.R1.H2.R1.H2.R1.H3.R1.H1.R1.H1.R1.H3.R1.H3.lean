import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s17720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 806234503185203220) (lf 57349) (lf 57349)) (node (lf 105015240155279) (lf 122057602613296) (lf 105015240155279) (lf 105015240155279)) (lf 1585337444088922144) (lf 3440993)) (node (node (lf 1216014782356905990) (lf 8590590003) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 3825639465) (lf 2056437) (lf 963877533110681628)) (node (node (lf 33537319477275) (lf 6936768482219049484300) (lf 33537319477275) (lf 33537319477275)) (lf 12953575611) (lf 139104597409980) (lf 11544018974)) (node (node (lf 55528088969251) (lf 129752305074196) (lf 55528088969251) (lf 55528088969251)) (lf 22549241934) (lf 3490079) (lf 1144046259633373248))) (node (node (node (lf 1597575) (lf 87968916832288) (lf 1597575) (lf 1597575)) (node (lf 132503030849709) (lf 1048644) (lf 132503030849709) (lf 132503030849709)) (lf 130307497681061) (lf 3482023)) (node (node (lf 1220629) (lf 9395339272) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 16712114357) (lf 107214867365946)) (node (node (lf 103914654638221) (lf 9396289548) (lf 103914654638221) (lf 103914654638221)) (lf 106115557171377) (lf 70926889590881) (lf 105564793733166)) (node (node (lf 11745435815) (lf 122056126218266) (lf 11745435815) (lf 11745435815)) (lf 1108007568553951382) (lf 3260715) (lf 12013043720))) (node (node (node (lf 10000375941) (lf 135800692932644) (lf 10000375941) (lf 10000375941)) (lf 1466531) (lf 2040037) (lf 3416479)) (node (node (lf 1253401) (lf 103358656905224) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 1693423836756623476) (lf 1008913530995081268)) (node (node (lf 88521357582479) (lf 846754799835119630) (lf 88521357582479) (lf 88521357582479)) (lf 1459221259480481796) (lf 3178761) (lf 139653010145376)) (node (node (lf 12416524453) (lf 122056528871456) (lf 12416524453) (lf 12416524453)) (lf 1794139) (lf 3350935) (lf 720652914179440652))) (node (node (node (lf 1188972293469052932) (lf 1466436) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 9002857884217955877012) (lf 139104127590573) (lf 15033983072)) (node (node (lf 50031738724379) (lf 6493920523659648335884) (lf 50031738724379) (lf 50031738724379)) (lf 103915996946589) (lf 16980598971) (lf 131956429316192)) (node (node (lf 10625756950164884652056) (lf 720657308803399700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8634058124478226382986) (lf 3326223) (lf 131953476337716)) (node (node (lf 130304812884109) (lf 999889283538616356) (lf 130304812884109) (lf 130304812884109)) (lf 52232909938719) (lf 3342667) (lf 12013633548)))) (node (node (node (node (lf 286727) (lf 81369229582356) (lf 286727) (lf 286727)) (node (lf 104465417232526) (lf 12617039932) (lf 104465417232526) (lf 104465417232526)) (lf 6913040483) (lf 3457381)) (node (node (lf 783713206178758790) (lf 14899142750) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362543129) (lf 1859763) (lf 107213927809064)) (node (node (lf 18143888187405) (lf 8191147079233580695564) (lf 18143888187405) (lf 18143888187405)) (lf 12819325103) (lf 8523833407) (lf 95668786282536)) (node (node (lf 10773348927598900822020) (lf 738675006653104154) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 6107603027) (lf 3195173) (lf 135799081689100))) (node (node (node (lf 1597603) (lf 16577200160) (lf 1597603) (lf 1597603)) (node (lf 132504104607913) (lf 129749620490310) (lf 132504104607913) (lf 132504104607913)) (lf 134706081079461) (lf 3506547)) (node (node (lf 46732801155093) (lf 738671705165299720) (lf 46732801155093) (lf 46732801155093)) (lf 4094124059) (lf 16443547829) (lf 125357413204068)) (node (node (lf 846764701413228684) (lf 81373390077966) (lf 846764701413228684) (lf 846764701413228684)) (lf 7121298999747529801888) (lf 14167680482238421467232) (lf 16107601972)) (node (node (lf 8486285992611741450374) (lf 90170691190816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16711950551) (lf 3211569) (lf 7986610184))) (node (node (node (lf 1006706695) (lf 11811577904) (lf 1006706695) (lf 1006706695)) (lf 31339638464533) (lf 1974441) (lf 13087473688)) (node (node (lf 31338296188937) (lf 129749620391944) (lf 31338296188937) (lf 31338296188937)) (lf 11658630518499585720348) (lf 2039993) (lf 1144021519816441908)) (node (node (lf 105014032031887) (lf 78073916063758) (lf 105014032031887) (lf 105014032031887)) (lf 181425459019842) (lf 3293449) (lf 1080956280014962716)) (node (node (lf 19998818338) (lf 792723698934480932) (lf 19998818338) (lf 19998818338)) (lf 6107586587) (lf 3195205) (lf 792710503654096908))) (node (node (node (lf 1155085) (lf 573491) (lf 1155085) (lf 1155085)) (lf 1515687) (lf 9298240007368015970476) (lf 16644595832)) (node (node (lf 10404369013426501156891) (lf 693631312992616460) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7084401006900703232156) (lf 2072701) (lf 1117018065000661092)) (node (node (lf 123708011454617) (lf 738671711339446292) (lf 123708011454617) (lf 123708011454617)) (lf 6376005711) (lf 3227925) (lf 1144019870012129344)) (node (node (lf 4228259887) (lf 129753378816036) (lf 4228259887) (lf 4228259887)) (lf 140202833862815) (lf 3260753) (lf 76974404296716)))) (node (node (node (node (lf 9518817198302440767492) (lf 98416626024474) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35737416622121) (lf 12617515068) (lf 35737416622121) (lf 35737416622121)) (lf 55531981545509) (lf 3195245)) (node (node (lf 7600842271574514024582) (lf 16577822828) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8120639513) (lf 8121131061) (lf 954870334661230632)) (node (node (lf 88521223397525) (lf 999876089398984716) (lf 88521223397525) (lf 88521223397525)) (lf 17114325167) (lf 1148555360443547838) (lf 11678351406)) (node (node (lf 8412526040113757855906) (lf 96767358402586) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1531287650685304852) (lf 3326245) (lf 135799081369608))) (node (node (node (lf 2483101701) (lf 98417297113124) (lf 2483101701) (lf 2483101701)) (node (lf 1080969475564863656) (lf 14898937936) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6912794663) (lf 3408249)) (node (node (lf 6641530511650192507012) (lf 10737680392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 138001394393243) (lf 1040503) (lf 139651064365182)) (node (node (lf 18144022454287) (lf 720654014295048206) (lf 18144022454287) (lf 18144022454287)) (lf 869299194036617376) (lf 3252619) (lf 123158187999296)) (node (node (lf 31338833158153) (lf 103364830920736) (lf 31338833158153) (lf 31338833158153)) (lf 16711950549) (lf 3391797) (lf 2023432))) (node (node (node (lf 10134610055) (lf 135802303053884) (lf 10134610055) (lf 10134610055)) (lf 93091568007182266614972436) (lf 16846266603) (lf 1597612)) (node (node (lf 101715631349909) (lf 655368) (lf 101715631349909) (lf 101715631349909)) (lf 103916399599773) (lf 8389615675) (lf 131954483134528)) (node (node (lf 8191210140627843072142) (lf 999877188910710798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1925325) (lf 3244301) (lf 1080962877890134056)) (node (node (lf 97318390243469) (lf 90164651655204) (lf 97318390243469) (lf 97318390243469)) (lf 14967070875) (lf 3162439) (lf 846775145632071692))) (node (node (node (lf 147336437276676) (lf 122057803939910) (lf 147336437276676) (lf 147336437276676)) (lf 1466535) (lf 201219084435534) (lf 878294296514854936)) (node (node (lf 6862900449933387776138) (lf 6493974566855176880140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4362592315) (lf 14020102025499227619388) (lf 138554572824700)) (node (node (lf 1008911880453079192) (lf 103364025614356) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 647239) (lf 3408153) (lf 1135043457082949752)) (node (node (lf 3288719375) (lf 103365904662576) (lf 3288719375) (lf 3288719375)) (lf 9371954918371161129118) (lf 3391829) (lf 806232303759261710)))) (node (node (node (node (lf 1335429) (lf 806234503990509600) (lf 1335429) (lf 1335429)) (node (lf 167130062790702) (lf 122052099571780) (lf 167130062790702) (lf 167130062790702)) (lf 13134604257418382426180) (lf 3211631)) (node (node (lf 5570207763) (lf 720652908340805640) (lf 5570207763) (lf 5570207763)) (lf 16711622837) (lf 7852564533) (lf 1135014319756378152)) (node (node (lf 103914386186389) (lf 9395896332) (lf 103914386186389) (lf 103914386186389)) (lf 70922862567473) (lf 70927023841345) (lf 1966252)) (node (node (lf 8412526040113757855876) (lf 10335338522) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 52232641372183) (lf 3506473) (lf 98417028366344))) (node (node (node (lf 4630618117) (lf 11006271524) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 129757271130206) (lf 417827) (lf 417827)) (lf 16175128745) (lf 3187075)) (node (node (lf 2080579607) (lf 90165322481672) (lf 2080579607) (lf 2080579607)) (lf 1548349) (lf 2089207) (lf 1116999921649516590)) (node (node (lf 86441664369572614550798358) (lf 90169483231246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 3416479) (lf 138551351017536)) (node (node (lf 11342766245) (lf 10737991712) (lf 11342766245) (lf 11342766245)) (lf 2040033) (lf 3506491) (lf 1112470481216372748))) (node (node (node (lf 1188963496369373188) (lf 12617441340) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 6936804533563976614036) (lf 200119438647396) (lf 13087801408)) (node (node (lf 828750302635278484) (lf 1048584) (lf 828750302635278484) (lf 828750302635278484)) (lf 139101174472885) (lf 13946306041455445753914) (lf 131955624009812)) (node (node (lf 53328528793625) (lf 9530507278) (lf 53328528793625) (lf 53328528793625)) (lf 1925327) (lf 3162383) (lf 1117024660258488360)) (node (node (lf 130304007577741) (lf 90165322760228) (lf 130304007577741) (lf 130304007577741)) (lf 69825498701911) (lf 3195211) (lf 98415686500364))) (node (node (node (lf 918828891447050372) (lf 2023504) (lf 918828891447050372) (lf 918828891447050372)) (lf 2023615) (lf 16175177905) (lf 1116999920173121560)) (node (node (lf 8043618172539877081226) (lf 6493992581253686394892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8523341883) (lf 1139548161054703804) (lf 1144052856904466556)) (node (node (lf 811043) (lf 9932767252) (lf 811043) (lf 811043)) (lf 647183) (lf 3244315) (lf 1144046258425413678)) (node (node (lf 516143) (lf 11811733552) (lf 516143) (lf 516143)) (lf 70925010329681) (lf 3539287) (lf 98415820718094))))) (node (node (node (node (node (lf 286725) (lf 846775146168942612) (lf 286725) (lf 286725)) (node (lf 855780697969049742) (lf 129754184122416) (lf 855780697969049742) (lf 855780697969049742)) (lf 12987084341976450596896) (lf 3514795)) (node (node (lf 1216014783430647814) (lf 8590909520) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3825639449) (lf 2007267) (lf 131954482839580)) (node (node (lf 15944730714125) (lf 792710504929165324) (lf 15944730714125) (lf 15944730714125)) (lf 12953575599) (lf 2089087) (lf 123155906297886)) (node (node (lf 55528894308389) (lf 9933160468) (lf 55528894308389) (lf 55528894308389)) (lf 184724396580942) (lf 3277089) (lf 1135043461646352504))) (node (node (node (lf 1204363) (lf 10737836064) (lf 1204363) (lf 1204363)) (node (lf 132503030849705) (lf 129750962896964) (lf 132503030849705) (lf 132503030849705)) (lf 16443613413) (lf 3359091)) (node (node (lf 46730922074131) (lf 76974403977224) (lf 46730922074131) (lf 46730922074131)) (lf 9150449853405299277976) (lf 16980549861) (lf 107215270019136)) (node (node (lf 103914386137229) (lf 999876091680899084) (lf 103914386137229) (lf 103914386137229)) (lf 106115557171361) (lf 70926889590849) (lf 16107552814)) (node (node (lf 11745419427) (lf 129752707727386) (lf 11745419427) (lf 11745419427)) (lf 15101255893) (lf 3309867) (lf 16576446472))) (node (node (node (lf 11074117765) (lf 98418102403120) (lf 11074117765) (lf 11074117765)) (lf 1466515) (lf 16711983273) (lf 3359103)) (node (node (lf 18143619768329) (lf 12616957960) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977629) (lf 13872528070710259515448) (lf 131954483036212)) (node (node (lf 105014166282383) (lf 103363622961166) (lf 105014166282383) (lf 105014166282383)) (lf 11953940565910645915652) (lf 3211529) (lf 16644964472)) (node (node (lf 12416589993) (lf 129753110380576) (lf 12416589993) (lf 12416589993)) (lf 6376087635) (lf 3522881) (lf 1112477078286237708))) (node (node (node (lf 1155211) (lf 12013535300) (lf 1155211) (lf 1155211)) (lf 93696104730989123072213014) (lf 9298240007368016167116) (lf 15302418532)) (node (node (lf 50031738707987) (lf 666609715228344332) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971885) (lf 17114816747) (lf 1117015865977405536)) (node (node (lf 10625756967207516209176) (lf 87970862596116) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15906480269) (lf 3522835) (lf 1008911881190768704)) (node (node (lf 846773498580074636) (lf 1062939679261327396) (lf 846773498580074636) (lf 846773498580074636)) (lf 69825364451359) (lf 3178833) (lf 9396215820)))) (node (node (node (node (lf 548871) (lf 81371847065620) (lf 548871) (lf 548871)) (node (lf 855780697969049742) (lf 12617121852) (lf 855780697969049742) (lf 855780697969049742)) (lf 8634112179769926238370) (lf 3506533)) (node (node (lf 927828394254614662) (lf 15838576691) (lf 927828394254614662) (lf 927828394254614662)) (lf 8120705081) (lf 9224480056518695862450) (lf 878297596123529256)) (node (node (lf 33537319477269) (lf 846753700323491852) (lf 33537319477269) (lf 33537319477269)) (lf 12819325087) (lf 115457138711704186634616894) (lf 98967321215016)) (node (node (lf 99517413531813) (lf 90170288537626) (lf 99517413531813) (lf 99517413531813)) (lf 6107619411) (lf 3227941) (lf 76969236594696))) (node (node (node (lf 7158066364012550996100) (lf 846775147242684452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864788446912544936) (lf 14898937926) (lf 864788446912544936) (lf 864788446912544936)) (lf 1099008066820260004) (lf 3539315)) (node (node (lf 46732801187861) (lf 9932275720) (lf 46732801187861) (lf 46732801187861)) (lf 8254890043) (lf 16443416757) (lf 126456924831846)) (node (node (lf 846763051944411276) (lf 84671925010446) (lf 846763051944411276) (lf 846763051944411276)) (lf 869299194305118384) (lf 3162371) (lf 138550545711156)) (node (node (lf 1384489) (lf 738678308409212960) (lf 1384489) (lf 1384489)) (lf 15101255833) (lf 3244337) (lf 417800))) (node (node (node (lf 2617319431) (lf 12013928496) (lf 2617319431) (lf 2617319431)) (lf 33538661720085) (lf 2039977) (lf 13087506460)) (node (node (lf 10330428900450345598996) (lf 8590491656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11658900736126696718364) (lf 2056315) (lf 954870336271843392)) (node (node (lf 122606218076303) (lf 78070694854670) (lf 122606218076303) (lf 122606218076303)) (lf 1695949) (lf 3326217) (lf 1080959578549895196)) (node (node (lf 19998916654) (lf 96768029491236) (lf 19998916654) (lf 19998916654)) (lf 8255135771) (lf 3227973) (lf 806241099718197260))) (node (node (node (lf 147336437276676) (lf 1466438) (lf 147336437276676) (lf 147336437276676)) (lf 1515671) (lf 9298226494919463764140) (lf 16913031292)) (node (node (lf 10404369013426366930962) (lf 84671790792716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808194401697964) (lf 70926889607277) (lf 1144039662764933220)) (node (node (lf 864779649745649816) (lf 792714902841458708) (lf 864779649745649816) (lf 864779649745649816)) (lf 663631) (lf 3277077) (lf 1135030262943416416)) (node (node (lf 3288719375) (lf 11006902308) (lf 3288719375) (lf 3288719375)) (lf 9371954918371161194702) (lf 3293521) (lf 98415686975500)))) (node (node (node (node (lf 1106053) (lf 84670381948954) (lf 1106053) (lf 1106053)) (node (lf 1369129474381430824) (lf 573508) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 64328745918533) (lf 3244397)) (node (node (lf 1204243) (lf 1466496) (lf 1204243) (lf 1204243)) (lf 12953526453) (lf 8389566565) (lf 1008913530189774888)) (node (node (lf 88521223397517) (lf 76974404435980) (lf 88521223397517) (lf 88521223397517)) (lf 17114325151) (lf 140204243140798) (lf 12081004596)) (node (node (lf 8412490009117514285188) (lf 103364428267546) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 134154714497172) (lf 3375401) (lf 98415820259336))) (node (node (node (lf 4630585349) (lf 90165322604580) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 15838576720) (lf 1466419) (lf 1466419)) (lf 13208400238163494748198) (lf 3424633)) (node (node (lf 7822122132367603810436) (lf 792723697592205320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855787295844221082) (lf 974951) (lf 878304193596047406)) (node (node (lf 52229017165851) (lf 6936714440123032567822) (lf 52229017165851) (lf 52229017165851)) (lf 869298094524989600) (lf 3293443) (lf 125357211287616)) (node (node (lf 31339370061833) (lf 10737975328) (lf 31339370061833) (lf 31339370061833)) (lf 15101239449) (lf 3359031) (lf 129754385448968))) (node (node (node (lf 11208351879) (lf 103366106071100) (lf 11208351879) (lf 11208351879)) (lf 103916265447589) (lf 1941613) (lf 13087653934)) (node (node (lf 10805780629) (lf 8590589960) (lf 10805780629) (lf 10805780629)) (lf 139100906021021) (lf 8523833435) (lf 1116999922857476160)) (node (node (lf 1318945) (lf 78073916162062) (lf 1318945) (lf 1318945)) (lf 1679499) (lf 3260685) (lf 1080966176425066536)) (node (node (lf 130304007577765) (lf 90165322743844) (lf 130304007577765) (lf 130304007577765)) (lf 16846119067) (lf 3211591) (lf 1112492471449255948))) (node (node (node (lf 112711552966797) (lf 655411) (lf 112711552966797) (lf 112711552966797)) (lf 1466519) (lf 201217473626158) (lf 107213927677976)) (node (node (lf 8043492070650799079562) (lf 720652910756888588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8523358271) (lf 139105067180221) (lf 139654084452478)) (node (node (lf 1335331) (lf 9932668948) (lf 1335331) (lf 1335331)) (lf 5302181903) (lf 3490073) (lf 1144050656337707128)) (node (node (lf 3154436111) (lf 96761721421872) (lf 3154436111) (lf 3154436111)) (lf 9371954918370892693662) (lf 3490133) (lf 806234502782550030)))) (node (node (node (node (lf 1597573) (lf 846775146974248992) (lf 1597573) (lf 1597573)) (node (lf 167130062790696) (lf 8590590020) (lf 167130062790696) (lf 167130062790696)) (lf 13134604257418382426148) (lf 3285391)) (node (node (lf 82814444134824463330082835) (lf 738667307118723080) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953526441) (lf 7852433461) (lf 1144021519011135528)) (node (node (lf 103914386186381) (lf 999876089399083020) (lf 103914386186381) (lf 103914386186381)) (lf 70922862567457) (lf 70927023808609) (lf 17047060606)) (node (node (lf 3154452519) (lf 10335420442) (lf 3154452519) (lf 3154452519)) (lf 12618104422856248672278) (lf 3162411) (lf 98417296834568))) (node (node (node (lf 2483200005) (lf 12013830180) (lf 2483200005) (lf 2483200005)) (node (lf 417811) (lf 14899216478) (lf 417811) (lf 417811)) (lf 16712081637) (lf 3219847)) (node (node (lf 5838675991) (lf 11006148616) (lf 5838675991) (lf 5838675991)) (lf 35738222026805) (lf 2023655) (lf 1135014320159031342)) (node (node (lf 88521357615247) (lf 792711604306575374) (lf 88521357615247) (lf 88521357615247)) (lf 1728707) (lf 3514795) (lf 139650862661696)) (node (node (lf 11879653543) (lf 87969520730144) (lf 11879653543) (lf 11879653543)) (lf 1843353) (lf 3195197) (lf 806229005090111500))) (node (node (node (lf 1188972292462395396) (lf 12013060164) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 9002857885867424759972) (lf 200119438647396) (lf 14228676692)) (node (node (lf 1269787) (lf 639588117464072204) (lf 1269787) (lf 1269787)) (lf 106115557073053) (lf 17114833147) (lf 1117009268907638868)) (node (node (lf 53330676293663) (lf 693635711039127572) (lf 53330676293663) (lf 53330676293663)) (lf 1794243) (lf 3211535) (lf 1135039058768003112)) (node (node (lf 103915460010125) (lf 11006427172) (lf 103915460010125) (lf 103915460010125)) (lf 53332690001951) (lf 3244363) (lf 135799081844748))) (node (node (node (lf 918828892453707914) (lf 122057803939920) (lf 918828892453707914) (lf 918828892453707914)) (lf 1368215) (lf 16175169712) (lf 1135014318682636312)) (node (node (lf 1286173) (lf 738667310071709708) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 139105000128700) (lf 11543969816)) (node (node (lf 11208532131) (lf 999880487445594132) (lf 11208532131) (lf 11208532131)) (lf 14966972559) (lf 3277083) (lf 1080987068756918336)) (node (node (lf 385039) (lf 999895880608301104) (lf 385039) (lf 385039)) (lf 53332689952801) (lf 3211615) (lf 12013649934))))) (node (node (node (node (node (lf 548869) (lf 98416223354900) (lf 548869) (lf 548869)) (node (lf 104465417232550) (lf 11812208688) (lf 104465417232550) (lf 104465417232550)) (lf 15101321377) (lf 3375461)) (node (node (lf 1216014783430770703) (lf 14898937907) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8120639541) (lf 2007219) (lf 1116999920441557020)) (node (node (lf 33537051025429) (lf 792710505600253964) (lf 33537051025429) (lf 33537051025429)) (lf 12953575583) (lf 8658083935) (lf 136350046027806)) (node (node (lf 10773132748219717271556) (lf 87971265249306) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 22549364817) (lf 3326241) (lf 1144050660901109880))) (node (node (node (lf 1335443) (lf 12013797408) (lf 1335443) (lf 1335443)) (node (lf 132504104607919) (lf 655430) (lf 132504104607919) (lf 132504104607919)) (lf 15906676901) (lf 3391859)) (node (node (lf 29139004497941) (lf 78070694395912) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 16980549845) (lf 117660831809622)) (node (node (lf 720662262378037388) (lf 1062926486464200716) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557105825) (lf 70926889394241) (lf 102266661453876)) (node (node (lf 11745419399) (lf 10335813658) (lf 11745419399) (lf 11745419399)) (lf 16711868629) (lf 3326251) (lf 12013060104))) (node (node (node (lf 11074183301) (lf 135801497747504) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 2040049) (lf 3383707)) (node (node (lf 18143619751945) (lf 5369266184) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311901) (lf 1693419988264583224) (lf 1116999922052169780)) (node (node (lf 122606352326799) (lf 78070694838286) (lf 122606352326799) (lf 122606352326799)) (lf 12027664488512300269574) (lf 3227913) (lf 17047617662)) (node (node (lf 828759099802173604) (lf 10738466848) (lf 828759099802173604) (lf 828759099802173604)) (lf 8255168603) (lf 3547567) (lf 806234502648332300))) (node (node (node (lf 1171595) (lf 5369282611) (lf 1171595) (lf 1171595)) (lf 1515699) (lf 9298240007368016167084) (lf 15436636262)) (node (node (lf 10404224882845128286226) (lf 81373255860236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971869) (lf 17114816699) (lf 1135030264486920288)) (node (node (lf 123708011454623) (lf 90169885884436) (lf 123708011454623) (lf 123708011454623)) (lf 1695823) (lf 3178773) (lf 1116998272247857216)) (node (node (lf 1062952877965025420) (lf 90168544067620) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 69825364418591) (lf 3211601) (lf 999897532962947084)))) (node (node (node (node (lf 286739) (lf 135799618797588) (lf 286739) (lf 286739)) (node (lf 104465350049934) (lf 122058407919676) (lf 104465350049934) (lf 104465350049934)) (lf 1876069) (lf 3359079)) (node (node (lf 927837190347636870) (lf 15839158380) (lf 927837190347636870) (lf 927837190347636870)) (lf 3825541145) (lf 8121131109) (lf 878300894658461736)) (node (node (lf 33537319477261) (lf 103363488743436) (lf 33537319477261) (lf 33537319477261)) (lf 17114325179) (lf 140204511772894) (lf 102265856147496)) (node (node (lf 125906229502117) (lf 738675009874329626) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 3260709) (lf 98415686025224))) (node (node (node (lf 872488965) (lf 98417297096740) (lf 872488965) (lf 872488965)) (node (lf 1080961229026328744) (lf 15838576710) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1892455) (lf 3252619)) (node (node (lf 83417800140907063963435012) (lf 10334978056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 94905178124558541550665754) (lf 2023543) (lf 16107724972)) (node (node (lf 846764701413179532) (lf 720654011073822734) (lf 846764701413179532) (lf 846764701413179532)) (lf 869299194305118368) (lf 3195139) (lf 139650057355316)) (node (node (lf 26940786663433) (lf 792721500716531744) (lf 26940786663433) (lf 26940786663433)) (lf 1761433) (lf 3309873) (lf 1466376))) (node (node (node (lf 4764803079) (lf 11812134960) (lf 4764803079) (lf 4764803079)) (lf 93091568025198314593337380) (lf 1117024664420122792) (lf 13087522846)) (node (node (lf 88520954929301) (lf 5369282568) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187757) (lf 8523849851) (lf 1008913531800387648)) (node (node (lf 122606218043535) (lf 9530032142) (lf 122606218043535) (lf 122606218043535)) (lf 1679555) (lf 3178765) (lf 1080956280149180446)) (node (node (lf 19998916642) (lf 846766894463025188) (lf 19998916642) (lf 19998916642)) (lf 14967070931) (lf 3293509) (lf 792710508217499660))) (node (node (node (lf 17985282052) (lf 974918) (lf 17985282052) (lf 17985282052)) (lf 2023609) (lf 9298240007367613317292) (lf 17047249022)) (node (node (lf 87421711769747) (lf 693631317019148300) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 68727732019261) (lf 1144040762276560998)) (node (node (lf 1008894837821505688) (lf 96766955749396) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 5436465167) (lf 3293461) (lf 1144040760733057126)) (node (node (lf 401455) (lf 999889285820432420) (lf 401455) (lf 401455)) (lf 8265145767599913156766) (lf 3342673) (lf 76974404853772)))) (node (node (node (node (lf 1138821) (lf 12013748250) (lf 1138821) (lf 1138821)) (node (lf 1369129474381430824) (lf 8590508100) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 59930162274341) (lf 3309933)) (node (node (lf 1543675923) (lf 2023552) (lf 1543675923) (lf 1543675923)) (lf 12416622761) (lf 8389566517) (lf 131954482937896)) (node (node (lf 103914654638235) (lf 9395814412) (lf 103914654638235) (lf 103914654638235)) (lf 1581121) (lf 70927023841401) (lf 12483657786)) (node (node (lf 8412526037914533249156) (lf 10335322138) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1761367) (lf 3408169) (lf 98416222961672))) (node (node (node (lf 1409392645) (lf 98417297195044) (lf 1409392645) (lf 1409392645)) (node (lf 434227) (lf 1048656) (lf 434227) (lf 434227)) (lf 135255434215590) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 846766893925957640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1126004373065261234) (lf 974935) (lf 878307492130979886)) (node (node (lf 52229017165839) (lf 738668408778031118) (lf 52229017165839) (lf 52229017165839)) (lf 1597507) (lf 3318163) (lf 16107700288)) (node (node (lf 10920724719606218145828) (lf 87969520713760) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 2040021) (lf 3408183) (lf 806222408020246540))) (node (node (node (lf 22541666164743) (lf 12616958003) (lf 22541666164743) (lf 22541666164743)) (lf 101716973625493) (lf 24428519524) (lf 13087703092)) (node (node (lf 12416393365) (lf 14898937864) (lf 12416393365) (lf 12416393365)) (lf 106115557138605) (lf 8523833403) (lf 1135014321366990912)) (node (node (lf 18144022470681) (lf 122055320911886) (lf 18144022470681) (lf 18144022470681)) (lf 1695939) (lf 3293453) (lf 1080969474959999016)) (node (node (lf 103915728511117) (lf 11006410788) (lf 103915728511117) (lf 103915728511117)) (lf 1826911) (lf 3227975) (lf 98415686483980))) (node (node (node (lf 774704907278172292) (lf 1466448) (lf 774704907278172292) (lf 774704907278172292)) (lf 1564839) (lf 201219084238894) (lf 878300893584719896)) (node (node (lf 8043618172539944263818) (lf 87970325725196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4228341807) (lf 139104664527037) (lf 1135043458626453624)) (node (node (lf 303139) (lf 81369229738004) (lf 303139) (lf 303139)) (lf 778319) (lf 3162395) (lf 1144052855360962684)) (node (node (lf 385063) (lf 96762392510512) (lf 385063) (lf 385063)) (lf 9371950412022486253726) (lf 3359063) (lf 846775145766289422)))) (node (node (node (node (lf 1204359) (lf 98417028661280) (lf 1204359) (lf 1204359)) (node (lf 97318524526761) (lf 14898937924) (lf 97318524526761) (lf 97318524526761)) (lf 13134604253569890156580) (lf 3309935)) (node (node (lf 10403094675) (lf 792710503452475400) (lf 10403094675) (lf 10403094675)) (lf 12953526425) (lf 16980582645) (lf 107214062059566)) (node (node (lf 88521223348365) (lf 122055186694156) (lf 88521223348365) (lf 88521223348365)) (lf 70922862469153) (lf 70927023808577) (lf 98967723868206)) (node (node (lf 6912548903) (lf 999883785980477466) (lf 6912548903) (lf 6912548903)) (lf 14967038163) (lf 3195179) (lf 98418102239240))) (node (node (node (lf 4630683653) (lf 11006828580) (lf 4630683653) (lf 4630683653)) (node (lf 1482931) (lf 15838740588) (lf 1482931) (lf 1482931)) (lf 1974501) (lf 3277179)) (node (node (lf 5838659603) (lf 90168543707144) (lf 5838659603) (lf 5838659603)) (lf 68723839311931) (lf 2023639) (lf 1144021519413788718)) (node (node (lf 105014166282395) (lf 792711605111881742) (lf 105014166282395) (lf 105014166282395)) (lf 1859779) (lf 3547567) (lf 16107962464)) (node (node (lf 101716705222821) (lf 10738073632) (lf 101716705222821) (lf 101716705222821)) (lf 16711950489) (lf 3277117) (lf 1112473779751305228))) (node (node (node (lf 9740061028098481635332) (lf 12013142084) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 9002857885867424759956) (lf 139104396091621) (lf 14362894422)) (node (node (lf 32437673631771) (lf 78074720927756) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472877) (lf 16980599019) (lf 1135023667417153620)) (node (node (lf 53328528777241) (lf 693635711844433940) (lf 53328528777241) (lf 53328528777241)) (lf 1925315) (lf 3244303) (lf 1144046258022760488)) (node (node (lf 130304812884133) (lf 90168543985700) (lf 130304812884133) (lf 130304812884133)) (lf 69825498701855) (lf 3260747) (lf 98415686582284))) (node (node (node (lf 7527046286980775231620) (lf 135804584968272) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 2023591) (lf 111830139851395718072385586) (lf 1144021517937393688)) (node (node (lf 18143888236565) (lf 90169349013516) (lf 18143888236565) (lf 18143888236565)) (lf 8523341871) (lf 139105000063164) (lf 105563585773596)) (node (node (lf 15235063971) (lf 81372451045396) (lf 15235063971) (lf 15235063971)) (lf 184724396580942) (lf 3293467) (lf 1117024661869101120)) (node (node (lf 3154436111) (lf 11811815472) (lf 3154436111) (lf 3154436111)) (lf 70925010329633) (lf 3318163) (lf 1062947927880466446))))) (node (node (node (node (node (lf 155655) (lf 98416223371284) (lf 155655) (lf 155655)) (node (lf 96768768655502) (lf 12617023548) (lf 96768768655502) (lf 96768768655502)) (lf 15101313184) (lf 3391845)) (node (node (lf 9961593105864873598982) (lf 14899634270) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4362543145) (lf 2056371) (lf 131954482855966)) (node (node (lf 33537051025421) (lf 96766418878476) (lf 33537051025421) (lf 33537051025421)) (lf 17114341567) (lf 8523833439) (lf 11544100904)) (node (node (lf 10773348921001831055364) (lf 738675005847797786) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5839167571) (lf 3178789) (lf 1144052859924365436))) (node (node (node (lf 1597587) (lf 10738393120) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 122052099571782) (lf 132504104607917) (lf 132504104607917)) (lf 16443547813) (lf 3473779)) (node (node (lf 46731190542357) (lf 9529573384) (lf 46731190542357) (lf 46731190542357)) (lf 4228358203) (lf 16980549813) (lf 123158389948512)) (node (node (lf 846764701413228692) (lf 666610815545278478) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288670369) (lf 70926620958785) (lf 105565196386356)) (node (node (lf 15503581351) (lf 738678305187987488) (lf 15503581351) (lf 15503581351)) (lf 1843415) (lf 3178801) (lf 5369126920))) (node (node (node (lf 1105927) (lf 98418102419504) (lf 1105927) (lf 1105927)) (lf 33538930286613) (lf 16712081577) (lf 3309953)) (node (node (lf 31337759285257) (lf 557064) (lf 31337759285257) (lf 31337759285257)) (lf 68723570810909) (lf 2040053) (lf 1135014320561684532)) (node (node (lf 87421577519247) (lf 9530015758) (lf 87421577519247) (lf 87421577519247)) (lf 12027736546106338197510) (lf 3260681) (lf 139654620758136)) (node (node (lf 163831125229602) (lf 1062937481580478496) (lf 163831125229602) (lf 163831125229602)) (lf 6376087579) (lf 3178821) (lf 1112479277309526028))) (node (node (node (lf 1269899) (lf 7986610246) (lf 1269899) (lf 1269899)) (lf 1564857) (lf 8855504637150434525356) (lf 1966275)) (node (node (lf 10404368998033204142098) (lf 6493947545257412608012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905906333) (lf 9372081034554964132026) (lf 1144037463741677664)) (node (node (lf 123708011454621) (lf 8191093040436098662420) (lf 123708011454621) (lf 123708011454621)) (lf 5436465223) (lf 3195157) (lf 1135012670757371968)) (node (node (lf 1433647) (lf 122056797306916) (lf 1433647) (lf 1433647)) (lf 105785658228184424664121374) (lf 3244369) (lf 1112518859728715788)))) (node (node (node (node (lf 548899) (lf 12013699092) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 129754989428796) (lf 1450033) (lf 1450033)) (lf 59930162520133) (lf 3178861)) (node (node (lf 927837191354310794) (lf 15838666860) (lf 927837191354310794) (lf 927837191354310794)) (lf 8120639529) (lf 8121131093) (lf 878307491728326696)) (node (node (lf 33537050976269) (lf 9395798028) (lf 33537050976269) (lf 33537050976269)) (lf 12819226783) (lf 140204511772862) (lf 105564391079976)) (node (node (lf 6641602578041397330052) (lf 792718201376342042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 64327135043605) (lf 3309861) (lf 76973799997448))) (node (node (node (lf 1409359877) (lf 135800692441124) (lf 1409359877) (lf 1409359877)) (node (lf 1080969475564880044) (lf 1048646) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6913024071) (lf 3375481)) (node (node (lf 99516339658901) (lf 87966299193352) (lf 99516339658901) (lf 99516339658901)) (lf 105016045559963) (lf 991351) (lf 136352529481848)) (node (node (lf 1302559) (lf 87970459942926) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 3227907) (lf 105565599039546)) (node (node (lf 26940786647049) (lf 96767761055776) (lf 26940786647049) (lf 26940786647049)) (lf 16711868569) (lf 3326257) (lf 974856))) (node (node (node (lf 4764852231) (lf 103366106054716) (lf 4764852231) (lf 4764852231)) (lf 93091568025198314593337364) (lf 15906726115) (lf 13087604776)) (node (node (lf 10805780631) (lf 573448) (lf 10805780631) (lf 10805780631)) (lf 139100906021045) (lf 8389615707) (lf 1035935129564659776)) (node (node (lf 122608365592719) (lf 9530114062) (lf 122608365592719) (lf 122608365592719)) (lf 1794253) (lf 3195149) (lf 1144008874627416104)) (node (node (lf 103915728511141) (lf 103365099356196) (lf 103915728511141) (lf 103915728511141)) (lf 16846151899) (lf 3342661) (lf 1112485874379390988))) (node (node (node (lf 17985404941) (lf 2023494) (lf 17985404941) (lf 17985404941)) (lf 1564851) (lf 8523669551) (lf 878287699444989976)) (node (node (lf 102815008792731) (lf 6051252709085342334988) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808193998979228) (lf 70926889492541) (lf 136355549569144)) (node (node (lf 1008911880453079196) (lf 846758098370002964) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6375989319) (lf 3375385) (lf 139654084264062)) (node (node (lf 4228259887) (lf 846773491532791856) (lf 4228259887) (lf 4228259887)) (lf 9371954918371161194654) (lf 3375445) (lf 135799082319884)))) (node (node (node (node (lf 1204357) (lf 10335739930) (lf 1204357) (lf 1204357)) (node (lf 167129056133160) (lf 655428) (lf 167129056133160) (lf 167129056133160)) (lf 64328208785445) (lf 3162479)) (node (node (lf 1812111379) (lf 135805524770924) (lf 1812111379) (lf 1812111379)) (lf 12416622745) (lf 7852564565) (lf 1116999921246863400)) (node (node (lf 86322065875085) (lf 76974404452364) (lf 86322065875085) (lf 86322065875085)) (lf 35738221944865) (lf 70927023841377) (lf 12886310976)) (node (node (lf 8412526040113556504708) (lf 84667764621338) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232641470535) (lf 3457321) (lf 98416625664008))) (node (node (node (lf 2483134469) (lf 90167940087844) (lf 2483134469) (lf 2483134469)) (node (lf 483379) (lf 129750962896976) (lf 483379) (lf 483379)) (lf 1974503) (lf 3473785)) (node (node (lf 7822230220957683957892) (lf 90164517175304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1126004372998078618) (lf 2040055) (lf 131954482987054)) (node (node (lf 52228882915343) (lf 738668409583337486) (lf 52228882915343) (lf 52228882915343)) (lf 565315) (lf 3326211) (lf 136352327729216)) (node (node (lf 10920724715757726105608) (lf 87966299504672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16711852185) (lf 3522871) (lf 806225706555179020))) (node (node (node (lf 9740061028098481635332) (lf 12617932860) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103915996881045) (lf 24428642413) (lf 13087752250)) (node (node (lf 12416458905) (lf 15838576648) (lf 12416458905) (lf 12416458905)) (lf 106115557138589) (lf 8255135803) (lf 1144021520621748288)) (node (node (lf 35736342749209) (lf 129751902421006) (lf 35736342749209) (lf 35736342749209)) (lf 1794255) (lf 3326221) (lf 1080987067146305576)) (node (node (lf 130304812916909) (lf 999889283538518052) (lf 130304812916909) (lf 130304812916909)) (lf 53332690034775) (lf 3162443) (lf 135799081828364))) (node (node (node (lf 918820095354028164) (lf 974928) (lf 918820095354028164) (lf 918820095354028164)) (lf 1564823) (lf 1648386739695894574) (lf 131954482806808)) (node (node (lf 8043618171440365453450) (lf 720652914783420428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4228341791) (lf 139105000128748) (lf 1144050657881211000)) (node (node (lf 319523) (lf 9932685332) (lf 319523) (lf 319523)) (lf 6375989263) (lf 3195163) (lf 1080969475362652206)) (node (node (lf 4228243471) (lf 11811717168) (lf 4228243471) (lf 4228243471)) (lf 1843297) (lf 3408215) (lf 98415820701710)))) (node (node (node (node (lf 1335431) (lf 87966299349024) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 15838576708) (lf 106114751783085) (lf 106114751783085)) (lf 15906676963) (lf 3342703)) (node (node (lf 10403111059) (lf 76970377445384) (lf 10403111059) (lf 10403111059)) (lf 16711688377) (lf 16712114405) (lf 107214464712756)) (node (node (lf 103914654638229) (lf 129751768203276) (lf 103914654638229) (lf 103914654638229)) (lf 96718788228421268288241696) (lf 70927023611969) (lf 102266258800686)) (node (node (lf 6912598055) (lf 1062934181703188506) (lf 6912598055) (lf 6912598055)) (lf 14967038103) (lf 3244331) (lf 103366105989128))) (node (node (node (lf 4630814725) (lf 98417297588260) (lf 4630814725) (lf 4630814725)) (lf 1532083) (lf 16175112361) (lf 3375485)) (node (node (lf 14429708439) (lf 11811553288) (lf 14429708439) (lf 14429708439)) (lf 68723570860085) (lf 2039929) (lf 878307492533633076)) (node (node (lf 122606352326811) (lf 96766553096206) (lf 122606352326811) (lf 122606352326811)) (lf 1459212463387459588) (lf 3383707) (lf 136354475212896)) (node (node (lf 11879653541) (lf 87969520812064) (lf 11879653541) (lf 11879653541)) (lf 2039961) (lf 3309885) (lf 720652909616037900))) (node (node (node (lf 1188972293469052934) (lf 557107) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 9002839869819446395028) (lf 139104396091565) (lf 15033524320)) (node (node (lf 32437539397651) (lf 639588121490604044) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472861) (lf 16980599003) (lf 1144030866671910996)) (node (node (lf 10625612834976808796184) (lf 84672327663636) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1925339) (lf 3293455) (lf 1008905284121002036)) (node (node (lf 130303739076749) (lf 11006509092) (lf 130303739076749) (lf 130303739076749)) (lf 69825364451415) (lf 3293515) (lf 9395658764))) (node (node (node (lf 1171471) (lf 129754385449040) (lf 1171471) (lf 1171471)) (lf 9076653869361316282518) (lf 2023669) (lf 878297595318222876)) (node (node (lf 18143888236557) (lf 738667313292935180) (lf 18143888236557) (lf 18143888236557)) (lf 8523341855) (lf 1139548161054703804) (lf 139648446742556)) (node (node (lf 1351717) (lf 122055723565076) (lf 1351717) (lf 1351717)) (lf 184724396580942) (lf 3326235) (lf 1135039060378615872)) (node (node (lf 97318524477583) (lf 999895880608383024) (lf 97318524477583) (lf 97318524477583)) (lf 70925010214945) (lf 3375457) (lf 806229005626982420))))))
set_option maxRecDepth 524288 in
private def p17720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa068c0490101033606680d104fd18f602481fb010518ee02480828c73139418682b48c5b07c423a462b810618a600481c88c4f07ac5264625805a2bd2298c0390a61188601a8a8c8c370d9c579461786ce0e02301c33715ed17160318a6a886712cc219433f866e0cfa1a1c33706850d0619b8340873712d41cd44c3896a2902257c4af0985131625784c48a1712c4285434786720d1a128c23504a10d1619c83448b830dec56c409b8b8a026a29bc5c10a6d16962e085a48b2317042c8457f8b8215fa2b0c5c10ac116d631d85b4802318ec00845898c7616222f9c6030be5182631086088c0f190431245fd8c82181a2efc5fd0c8d16fe2fe85be89b3186c26c452f8c5a14ba2eac62d0ba914b631c852c8a5718e429545dd8c72185a26cc63d09b111f6315847c8bb718a423e45d98c4e11f21a4c5dd0691175e2ed83488b6b17641a445638bbe0d22296c5d70691098e2da82628137158c04d40118a5a004229bc537002114ce29980108a5f14bc008452b8a560042580c11300ee0d3c0794a4d86e6293207ac06701e903c603380f081ef019c07b40f980ce03e2044c0650111024603280908a1b12e428640f380ce03ca03dc06300f501f6031807c80eb018c03a45138972144a12ec23d04b9069e25d81a6886b12ec21a440b867a102a045c065011501e6031807880ef018c03b43a1897a0e82546c103012e2a340384aff8b92150a0d4c1ff03512bf60ff827e8c3b17f430e4afb8a0a11d22a7c63b0a9d2be6022819295ef00e420a85308a9f153c0364af5956e0164528c28d14a129be537845495e700b4579454b8b82152a579c3810bca2bac0354a53809a2ada0ccc26308fa294c2da4191838209fa00cc19900320642578c14704fd29f61b88a7c95df14d42be45b784c617142db45778c7615da56cc06507a2052c56c4aed8a862bae31d854e957b019c55e4ad981e6007404549a1923a041c4d0459b95b2166a574c6890d46084434e47318e761cc428d873695cf13bc4e24ae584d20812571c31704312b8608e80d302d916be2e085ae8c4b189423e4adf81d600340e64ac386e22b0a56ec01f03252b6e18c89be8b03180c2c04611881a11522b3c6110c761792030c63b0acd017e030800100bd15a6316856895b318e42e34ad78342081215ac23f056916162e08584811f01940474ad5857a072a53ec36b06ea289a2f8ca7d0be12b4e04b80ac95a3009c1b04acf818202ca566c33d09152b2e0f582188b7718ec2dd4ac984aa02d2563ca670c1d2b160f381c895870dac51245bd8c3616f22abc5c10aad2b0606080588b07186c2c14abf8b3618e42d34ab5805a2ad255ec09d07a203ca55dc02d00d92ae62d685ea956f00b402d435386a60d2c045457b8c3615ea55aca4300d92ace0e7822a95630d341a98aaf848609040154a439486115a38ac2a90e2916b62fe85ac951700e45454aad806a042403546158282050c13f43f38bfa18521f7c3f306ae0fba555c35906be0fb253cc4b9061a29e2288c4b90a210ace11f82b28ab301642ac86390a8117862f08348955317242f24aa780722a960368aa386fe2a862ab85c10bd90ace18582b2953f0a7c183832a953b01b42a8805b0a8b18b42a24a9b8ab6191631d861087570eac1fa42ad846e0ab2321c6450c852a661e3813701cd2a5e13b8330952b059c1974a93951201b2548c55b0b9318ec2e44a8f8a9a01aa546c0e70aea1532545c06b067e2a262ab85c10b9d292e2ea862d0ab92586525808092b70e1c29c48e392c2238c07f895a883f107c2454a7b94f6093a126c235092212bc142824c8beb034c05845b3895e123c52084c50b6617d2528c1b504c629442c9424f846a093a29cc53915112a1625c8a84951317c41c84a878c8217c2542c4db0a1918be11e82d90526129c12e45b38c8a18ba2cbc6210b2d0ade11f84e5056d14fe13185b30a7e18bc2624a8388be120231ac307041118ce31a8632841312e41044261847a098231bc5970c4218da126c4c5049a2a062d886308a770e1c29d85f30721170e25384fa8a7b14f42e14a7f860e0cc253dca7b019529f632085708c4714fc311847c94f715c42d8c6410b6129e6272851094ef14fc2d9826284f709ec106450f8972143a3c2c4b90622144a2b9c53b0ae51e0e11f84b909ca122a12dc23d04b5097e11e825e8c1b136c27b456b8c1a19142c945018c8a17d2104c4db0a1d081e1038275041106a60bd81a889fb186c2b54259847a0962240c501090213f2199c23f05650cbe1998267065d1df63be87830a321e1253ac11d14e7018c020807694e3018c0ef8363008601e2537c6130b9718b42e54a6d84ea0caa150c29b054205c2535c1d100f10236032808c94d300dc03682170a9e18ec2d44a678c72166a298c06d0aa214c42e5834094cb0a4c19645a3866e105401f83408a6b14d42d14a63807e0cdc1a0818914c317342c7c5fd0b1d167631d859c94bf07c40414a5d81062916522859c94b700fc52cc1af009a016a52bc1ed0391295614e833094a7190431245d18c721742528c6450b65293e2cd86390a9929360278082947f0c4c26d8a3e94971534524c6390ab115d631c8574948f15dc522c63b0ab5290e30a85fd0aa9162e316858a94830e1c1cd4a3f89720fa428841a7834e10d20ddc1c3037609fa260c4af0981) (ReplayFast.packedGroup 6 0x45c55e4c15809a2d125f3cbe70c2d304e0d78bee951b07b453443d387a6023c5468c0a830f061c1a04b43835e01240188b4298230fec1bf4c0f808201f25a1c05b0a8616745a14c0d86c601f2075c2a901d5302e04e80f085db144c53c830705d9126624c824e895f0a3c2574c098aaa01b2603c3b7016130161498c03894e096a285c519099b1334285496186da25843204c0194ce072a5a7c379169e2b625fcc37917f1135626a850a865b0c141964b0185320972523c175030911660fd84588cbf190c2c9402b8cc2197c01543538276044c5808077003a0d4a043c1371532291c0434bff85b60cba143c217050e08625fec17514ad29ce08b8a7296f307ac52f8b79042d2fee02181db00f92fbe0268bef0c2d0a5e14b825897f32fe40414b6d96da178a589cb1300b12b760098adc97f3157c30e847497ef0dc45f14bf58b4a187a5f9c14303751cae125872a97e30db4024838117df2e0c02d4bed8a6a07325d6c12103aa01d25cac12100e910a612b818e884310a4210848a95a3103400c455983f615620aec36702b910ce1a78b9485630674204843280cf019c1e982b115a115ee1b98bac86930aa41a485630af614d456f4beb86c6078403d421b862e086a5f4c38317cf159c22a4be580660cfa5d9c039067d2eb62e88a49009e2eb4040839517652f8e026834697c3033c0b84bdf884a0d425eec50508e1035e06b805897b7013402c4bd986e20d125ebc1b50c6f18dc2624bd5870e0e425e9caa300d514fe0d6853e8bfb13142fe863095a32b4407b4bd186d60e025e7c045016a00940ca4bcd86e62eb25e5c36d06fd0fa61f483130a252f260198058978f0db4041455986da01242ac8082978b1fcc024879a978700cc018882c969300e45a44bc18c8617fa043c04f06e6021a5dfc36d07012ef601e833e96d712445b54bbb80722a4c19f4bb98092016a5dbc045016114c619b853096f7086456185ad16f52ed61b5852c92c301244b04bb3825e0fb25d8c01700ed290e5218070975f0c941174bad809e0d125d5c04d06892ea6554833e8bb300e403545978b2e17625b4c36316d111b60ce81b688cb10ec0c9435188ca0d4423644df87a203d20d1c02b155e068c13f44dd89ba137c1b04ba783da072a5d2c49109892e8e1888208863f1464179831e97430db41c08b8501052e7e01b806c95572dfc30b45c580861712287c35915560fac189850e973b05dc0cf81c882f300440ba817902ee2e4a5cdcb8d03252e662a28ace86170c2c3234b93836a2e4c20d415d809a2b2401983370a86174c2f28059068a0dfc06183fb02ba01ac54585510bee172c24b8340972f05140b84b7d880a2df25cac35f08cd2e4e2fe8594968b00bc5a240d797060dfa067c0d7019e09fa589cb130a8129062ce8aeb0b6a01b41e08003148203da5c8c59d15d616d4037806d01c2000c0e64b2b884a2caa5c7c4b708992e360b98010966f0f4459b4b8b837e074c1184a8f82ea2a3a5c4c52f0aa12e1e1bd814501152e162b085ec9707152c2f64b81809a2b260168ac896ff17542f34b7d86f60fb25bdc5eb07012a86550806c962f051458b4b799492169a0a8c3d102a12a46019837301a22a441a04abd82962af2535ca6b0ac52c2e004805a81d72c640754a6180662c2a0c3ca61030d2dde1b885b496eb0c240a6c14d01152c2e52d841516152c265848454868700fc20a834296e7013c1b98080959f00cc19f8059071a2b3a042c1f101092dc60f581c896df0de452f4b6d949229325b5c285095d29360fd8a4c8b37166c1a04b2982ea0042272c09716510c36272830d0a1d0c2e18580f696d3076403c4b67826203425b2c057048a06ac0c74afd882a1152184c08b15fa023215ac30905692d8e048814f829a053c13f4afd861e2bf25b0c09d01ed2ca609983c701cd2b260848b291689035606a8ac896bf0144029827e95e305245784b5d87920f2c5adc39116b317cc2ed45f7870e0e6c1c88a870bed2d5e25084c904b52d5631c83f496a70734527806e96a316dc2fc4b4f948a02125a6c377026a02025a5c04900b12d26544806a968f00e40364b45818a01625a1c1eb161914ce29a853296830d8c0ef804300f92cfe1b181d900f52cf61bb813701092cee181832a967301b4544ca8906812cde09f80f2966b167456cc17515b12cb65968aba966710341a04b318356016a597c02503252be657c825c9497292c5264ab795762bb455b4b2d8a5a153257ac13b15e92cae0e981bf008a064c01280b28817102c216834696532bb40354b2794b62bb455d4b25957615345248b1e8c5715542a68535149218aa547c52b151d107e211841e9647106c304c6090bb12c861e385e0963f0de431e4b1d86960d642334b1b8116014413f4af786f22bda58cc57b06912c5e1bd83f0962b10940c94ac788f2109423345d7894a13ea2c8c04303a201d222cc41502ea116456381c88313105404b833702ea0d242f085d70af616442e580e7031202ac1a14b1394920202588c087161f29140e44b0d82ea0722585caff06812c26296860e960f17842d285370392011c0f3808896072c0c0e44b0582ea10540e48ac708a92c0e2d285e095ef012452f4af58222191a579c40507d92b660fd81c8951b080415a453d8a7a11f2535c61d08e5290615281cc8c8f02740794641805a)) (q (ReplayFast.packedGroup 6 0x17942f185e70b921514284878b12da027408b8acf009a27e23c5ca01188e26423c4c9af117e0e0401985e50bce17242a283410826103c284896d157a17942e48be5066e16d4424884d16ba2642284c0c5184a27e2131ca03036f2f440db82630a1217942f585e30b5a18741b580330b920d04207841317ca0cdc2ce86451046209c18f4737866e12d65d584b50bd308dc18f45099386098e0db850904c62f4401985e50bce15144f481af00b600242ce8a568a1306dc13185088a7f10345374509836e2f4428485eb0b5a0d9450745098a12179c2a280c5184a28b229ec1ed163514262f285c917ca00cc1a0840d071a0bd44c041b7836e22c2276c04318e106de0db88d709b331a445d44ad870e2d645ea41b791ae2f441b585e30ba217ac2f2817f0f5e1eac0db42f58086076c17a4365862e0bf60f6821885eb048c12b82f1816e00940cb40a3814614aa0a7c11716c1046608c826d04f212b425b84b90f221f0c3f387cf0f121f6c019861706ce01345308bef0bca17ac2f185e70f8e06ac0d985c90b5a17442a28be506822eac6128b45071a125c20680bb01821ee45e782570fa60ca418b8ae30e761cdc17e853e8233247c178811911f2168c2e585e70c2e240a08cc2f1113a00cc47887cd0f92247c19b817f029e0d941bd8903121201341fd8c1118962aa42f585e30bce17a4209840f17de311c1c6861d0ba215144738be3175630945a2819d0a120e1c05d80c911c211d40da81190b26240453b862305ea13b41e284d8829f05fc178889d006623c43e687c9123e0cdc1b583810bca17ac2f185e70b9218742e8854517ca0d041c6840d081e14f402380531792016c5a28903018206ac4708be30a122f3c23a825503ce053c047453d86d60e042f5861d0f9a1f2404681e708e611d4481850980660dac1c085e50b920d045f284970bce15142f185d117de2eac6128431070e02ec06481b50b2629dc284862285e3247c17888ef05e2247c634826311350bc61788899123e0cdc3df87c106d62f442f185e50c8a16742f585ad0c3a17245f280330682125c207831f83da2e9c296845704320a1c23a84d1057a0e2429e831e85e3247c3c5826380660dac5e885e50bd6179c2e485ad0c3a15145f28341092e103c2e48be50b3a191419b81ed046e07240e58c610b6a115c1438219173a002426882f109660e245e486070186098a3c5c17f123e1e3c3c58bd10bc617442f585e506d606de63581b683cb01140f24c6b8b92168c6354c7d98d2269a63dcc6913bd116e2e683f308b531e653381c898ef10540c34c75878e03aa639c23d04820652638c1db18df048c03a414f8f962bc44738c47029e2422635c33703da31aa0f2c193032a095c0f24c6b8c3a16740e485b500120bcc635847498db0c5c5bd41b78b5a0dac17983fb036d31ae1ef834491df23bc634c03f082a29ba633c5eb17a130e60ed8a0a91730dec0a58c3901f1197e57e88b885e718742d683f303da115c23a8473042e086414382f30cbe11b25f4c1ed08e906461e8811b03b6137c07982af013e06445974bb594162b0c631456b82f62bc2278c41309e110a65da85e28563076c2144191837206420dbc1ed036e2fa410b8287056215ac2364aef82020aa45d38aef01d131961e38b1909c9318e080834896370c5c15482191802169a535c3c71335187e04e81170165094e0ed82528b5f0f4458d41b783da0cdc1ba8a6b08e60f0c1e286190c3e19142ce85af15fa115452b8287042e104c20781770b2e06da630c1ed08e5317e51889bd133613944bc4c5d8402023c182822e965f005c5974c5b847a09040cb4c59837a095400c4b31808e2cc456e414d821a26f2094c12d163604a2028c0510299315e58689de98ab0c941774bf383a611e421281bf0976006411e8bf2985b00e408382a9185a01c20a1c201028602225f9cb1d17e607fc100861518a70c9c0e1823097e70234047822d00a22fca628c039189f2a841c04c4d86e22eaa625cc2f182131261b48c47878e14b2622c24504ae25e4621c0c5168a001c0564bdf88f22f7a620c1bd04a503a61e3813301d130fe121823f01ed28ee1fd83ff147530f60458147061130ee1bd814b011530e600e808a838f14cc0e34119813a04640228257016d2aa619f8aa907092e3e1bd8145011d094e12980189637027407c46158c2a2c6a25dc4bb171d30de0a381ba986b0a4c1964c338bd60df257dc37515f52b465688340983f0c8411847458a0a1d12396c71d08de1cb2604c039181208da5eec2570031061e01f8186951f00dc54742ed950a0bb25a7c1fb169d2e2e1ba8bdc846b00bc11a4ac788f22e2a285c1d3158d026e11d809a89ab0d8c60f42f385e6142a17cc2f909a92e961428ba494df29bc1a04c0585b23012618cc2f07012be657c8018985f2aa41a04c2d97da155211bc23704720732105c303041530ae5508bd0971308ec11c803917121762214c045085130a61b68337047608e40248033070214dc2f64235847608d4613c0c50159302629a8c08984b01345e44c2386ce2f8a09ec115055e04f40784c21827e0f4408a80f2983f078403c4a6983e229a260ec5e3149217942ce81eb0c52297a60dc0f306ae022a60cc1bb046130461b48c108c7f01245a644f18c4618fc2784acd86762b3260bc12f0115139607e84e4957b) (ReplayFast.packedGroup 6 0x21944338379010218ec0fec0b905f607f431243af896212cc2384253820601aa03ac25300ea27f2143c97b013e257203ac25300ea28920f2c0cb0a7215c203ac3af00ea0a1c298840f082600e45dd81e502a60cdc036854d0ba2155429a861d0b5a0fcc1b884b4850f094c1d78075007201b42aa83f315fa1ea43d38337119a0a1c2a641e580ea00e41d7806d0a9a17442aa83f304a60cdc0f2865f18fa14c45dd86030826103c4ec8833106e0134626879108ae2b24179c387099e2d6a0f2c07504a60ebc179803900da155429a85ad07e601a42f489b708aa07b452b840d042e00240b981ab159207944ba45e980ea094c1d782f30a62103c209803900da15442a2804d00b22eec2a685d10aaa14d430e85ad07e60cdc1b88be3175614b425980bb0bd22b242fb81ed08db0f7c23a42f382fe00e4036854d0aaa0fcc19b87a90f4e2334143c3710f22115422b84cf0826103c30e85ad03da31841798217050e11b41e185968b9f132415140a38146016206ac04501a915ae1b78c468a97102424b853b883614ec305429185221312276c10901fe25ec0a5895c897b0f142964401973e155429a8bfc875f094c51943539782100218fc3ff145d0bd6149827e84a701d40f4c36b18a106de1ff8384830f2a8430b40f5808607a200bc01706a5027e1ba8c4680eb061c04f81b704a601d407a8043002e31a44c440f580ea027c0db818706a6266a03ac1b704a6061c03a804318f501d6129818718f6027c0db8075030e07a450589fd144a0dc419b82a9174e167c29a88d10baa158c62683c1078e0e545be8a3080eb027c0c380750276266a03ac075030e27f40db804304a6061c07a88d080eb027c0a2812f04a606dc0c3833713fa28c41e3837518d2158c2f089df0a6a15fc03a897909da282c073c2a9174d01d604b80e701f6041461c807484ab034c08e80b084a7061c519421b86f6051404841b79232061e04f8187036e094c12a821b0026010c00b8b8714020da419b878b1396171c2d1421b84aa0bd41b483d506a60cdc3c585e304350c4608e807485eb095419b8353140226441bd8145080a2e1c5c7836b00a60814188830307e205bc1e080fb02420d244f8425584a631a419b825506d20e042f182f50086005c624898a85eb00cc1b483810bca17241a0840f17ca125c2f185eb0c3a16b40a9833706a616743228c47102e17a212ac25504a50ac61d7817084ab00cc0a9833704aa2214444836b17a229bc2f285eb0bc6104c20786450b3a17242d6861d063e2f9212ac145080a2e1c5c7836b008e014c1c082050bce0c0c2a2817101822f22129c253002e004c5c382551471005e00980170276044c60d425386a6094c12ac369066e0e042f18c471345094e0198a39028a10145c38b8f06d6011c029820507020c0c2f381710a8a2b0210dc37d07f228120dbc09f030e22fc0db88ce83d3076c5ca41b791ae06dc02184d8836f0d9c19b835303d223541b388ad03da0f1c623856316062ddc2f1861d0012174c1be81b708e907a619b837b028a10145c38b8f008e014c102831107de0fc41ca83c1068a16d42e941c187f223620dcc4bd09720fba0dbc3d9068906b60ba8b02832316d430c4187920e061c04f88a1123e245401983810bca17241a0840f17ca125c2f185d10bd618742d6859d0c8a054c39b418786ce245208cc3030409027e08c809f036d040608080c504962b4a04fc9fd137a23445198187013e277a07ac18713bd027e04f88d101ea282c18b81910a9216b417e419191a2064404f80f5141600cc51881b9018206b45058317008200cc19b899b013a045c0598bb7071a095419f85c70ba202745128ac3175614b41e083df0c8e03dc0a4863906521cea0dcc31700b2002406d41ad95de282a07ac03305ea06b42e680090a6a295a04fc8d1032228cc04f8a0b062e28c40f485470b0625e4062810b02c60ff451a40db94ae2afc17e409f830e277c01980db133607a42a185c90682103408d8bfb069e30fc43c821b0372070457880f301ea027c157827e8437046c5fd834f187e076c0218b2f04a6064c2b580f281b7036c10d85430aee317a10dc1db01b600cc4bc8c5f018a03f42bc805f0ad2172c0d58c4515a106460c889bc835b00cc17a8aff00b601640d580c1056106464688a33030e277c0d68191157a266a0c8c8d1035a06442e7854b03d31e3c4bc419180660d04206819114160c5c561837b12f2266c51280c50216052c1e8804d168a15042a385d10b060d140b1839507ee0fb20c8c04303b6316c43c899b029606420d6c8d11466061c4ef88d114661ee41ea8033066e086c2e385cf0a9617444398877144a013402d8059035606cc0d680c101860ac4561834514162ed415483c918020e6c0f48b508563048c12b82b1004a2eda10dc87310ee086c0198337067e0bd41a08413081e2d745da47b9843625e23c8c3710a59086e10d85cf0a961e3e5a2804d1449086e04b80fd018a010c019833706821034512804d168a150c2a48061002216b40568173048a065c0ca81db0356086c50541878066168c20a81af0b9e061c2a58b0a85eb0d0419f840d071a0bd23c4c3070a25142602c805b018206ac5e74263899211320dbc919023304641b581b704c614241c085e50b92168c4e54509836e26bc0db82630f12010c45f83370702))) (q (q (ReplayFast.packedGroup 6 0x1e407d80130386046c4cd804d067225e401f80c5012e05d429585410aca171c02e80ad03060d020e1ca0b024e25e40ba824b14c6103443a847902b208bc2338c3d089e070c26482a689af025c154852f0b3e17c20fac5350ed9066650b88d1123226f460480bd90ee013401f8371067205d45dd806d0aaa15342a885350ba214b429585450b96315c2f88be3189a0e2405e8059068207e40fa84d7085e032420b8198845f08bc1168089060a30da3b6c2a90be11d3e63d8a168d530a3c0da465f8276022c323c35701f118ae0838625806e01c2305c3ff0705180e34f81830d5117ee01d810b049602b22f8c175039917be0eb8c1e83470754637406580ca08040d145e9812e03aa028c37b00a116fe3de87bb04fd15de04b810518e90f9e2bb85fb07cd166e01f859b1619165e09d874e8aeb25c4083895e8aa727043c789c48a7311e438c42eb89ee0baa178c257008a0bc2298c04916890b8617080b485e30d0419f840d071a0bc2276c5d50b3d13ae1b3837e834b068c0d2827e896307a44688b250cbd01560c2800700aa02b223bc5e517a10a1e134828685eb075c23342a7834e1132143c267041907060e088d4850305d46164247807217a211ac5f1019507f61ff8a3c83531094305417787fe23620afc1e70459056623c8b1c829329140e5410d847a09040c740e5817617da02fc23d05e9012e0368aeb0bca1534524836d0c8e03440ac8bca801b07a4468803909d614c403685510a8a17bc0f481bf001a15a42aa85350a9a103c2098bbb0c06083c19b8a7d0a5a0e240728109018a2b2411a8c4300be0024026804b0502073443381b509ae165a072cbbb066e00e4036854d14fa14b41c485510ad215142aa85350a62103c209840d0c0608dc07284bd021a202c5ad410d8ba2083c3058a0b144a2fdc259824681cb00e4513804d0ed9035625884b308ed00360fe81e909d617bc006837b011e07a427585ef01aa282c0f383d5007201b42a885450aaa14d42a6853108262eec301820f046e07240e5800902ee0a9c5648059018618942df886681ab079c1ea81bf007201b42a885690a8a155429a854d0a62104c2068bbb039e182c00c81c9048a00240728059018616fc4ba400d837e00e40368531081a13b40868a0b025e00e403685530b0615442b485450aaa14d42a68bbb0a62103c2098603041e0cdc0068149028e08dc0af85d1071a180c1078039066e035443b824681ab21ec43e897b013a035413f8053035210b45fb8a26821b06fc2a885690a8a155430e854d00720cdc0e7860b043e2cc400c823d048a03944be880d12f60a1c5788b8b085a06a2006c10d00da15442b485450a9a15d42aa8535046e00344098247133913b601c8531081a2eec036854d0aea15442a2856902960f5409785550a6a103c20983370c56052c1ea81bf039e182c00c84ed048a310c404880b12ba14e44ba462b94160434315804d15921db602c80c30b7d18ae00689968bdf07a431545bf8ba217dc6264539809a1e445648b5c848f04341ba852d097a0f0c30386230b2a17bc1c880c51592310c02f804b048e06d2284c5d10a9913ae284817f03d2007c4db804d003e208440f820f00720cdc2988bbb00da104c20785550a9a15441f985d10f2215145fb838914a60164218828d036a26fc2c9845709d6188a284c1e9003e180c4d3415f82120314621853902bd03960848c42801b0aa40e6800d01c907f60f481fd114a11c601c84ce83fb07a401c85090092180c3238abb0a622eec2a68413149207f456480c3169a15342e88647041e0de423885f7175507f6301801f041e00e440f882103f915c630585c91665142600f8039125a15c40df8531177601b4206838d0aaa15442df85451296013456489270c16282c284810d048a254c165c4ef06360b2a39fc5030e62147428f873e8e9f04540b5461b8ba22eaa309c09f0bc5007e00f81e91469144e277845684570f1c581421f839e31020b8cb8f040210140a281b9170e014c1bd861a803f08ac0b881bf007229bc206801f081e104c19b821f0a0a0dd43d48513039e282c277873708ae183c3098a670bba12f429685cb075e0f0c19f83910bde08dc3114513837e05fc1078add0286144c3a7876f086e11143b68773033a1e9e1478bd6843f08ac0b881bf007229bc206801f03d228c200fcb87028a10145c7801f0026014c0dc8201043e31cc5f0401f970e0514202837b171e004c00f8053037208040c7823d0c37033c30a8327172d05c601c817114de10543d387a913bd05c61158039170e05142028b8f00a606e41008a6f082a05c4112821f0e3105c60b8816f019e03ec41a879b0c3620c23dcc32515651ea61b48c508f4f07a44f0478f87f20df23c5c049162510a62148bd08457197c11580390bd218ae30189de845706fc0bf865f041e00e42f4862b0f160c940e7822b03ce00e42f488d100922ad438b851917f11e2e01c85e9141613bc55a88d08e77105422d85a28e6f13bc0878a428cbf07a44a7464795762bb45a5462b91a6220444181fd83fa2aea305c1cf17b908c619282308bd30db462741fd86f201242a6855114921514040808303fa01622b8c603126d14e608780a9057601640048b52899f0de40fd862b00d912d65d483808463073c1184427884e129c00c4471809215442a2854d1492) (ReplayFast.packedGroup 6 0x270c02e815f00ca025402081a300ba0dc419c85910b8a07440df810d01f6045c1a689b3105226c44c28033069229bc1e3840d02f62702032c05d00ca22c2074c45707e617ac30b406580ba0254050806511ea026e016804d06e20ce454e806d0a9a154457585d10a8a1794626805906fe02ec146852d01960e2c1eb856f0a020e6a032c9bd00bb019404a805d013601045b488d706e201040d188c302ee23641be80c98ace144a04dc05d11a1019602e88c700ba23441b8806500ba2282032c177154d017604d809500822da40d1805d00ca287c05eca0717a2179432285131441026e02e80650a5e243a032ca1700bb0254032805d013301040d1405d80ca025402e80990136057401988fd017a0d042e584d6817b11e40eb8033081a0d44274892107fe06dc2f285eb0bc610b42ce85df0ba212fc5868c2308de14a204dc0990136153c00689e8813723f4634891e813300cc5e881bf0ae2179202ec065012a017404c81bf0351026648c800d1465019604a80a1017a01045b4812900ca026c04c8a0e813702841b88339013227a4445888f029a268c04d8abd147101960208b6901420dc419c85910b8a074407d8117069a0194019885910aa283c4c98bd10bca172406485b480cb00cc050837106720264446889113460aa40df80e9147201440328a3d081a30bc0db4129817a0254505812900b905ee0288064825317141a68591022e0744538803306e20ce443c88751466266c63183c7037e28c4028853f00c902f604a8129017a057448680a106e20ce447e87e30fbe0534475809b123a0dec0a583d10b5e0a9431c85f107e214d41fb8c32829b00cc122409b82ea00cc02683710672312c6088417082217942f185c90b6a00442e884bd17ca0e24626847d0732026a05ec04d0672282c48c814d171202f44ef4129812a07e40ae80a1054e09244868045037e11e45ef84250866109c62c819302fa05ec21a844d124213ec1df83b507720ffc18d84e116561dec1968128854f074c124c099123d07e60bf809501420dc419c8a0b123200340a681f8848b0aa42f8859f0a6a172c2b18be505960d02117c1bf021901961bd804518b2064c56e8b2f02f601945b140c997ca03241a041f9951617645a4854d092e17445f18c4d085e14ea0aec03302b903a61e38b1901d10326209840f16b902660198371067229bc5e88413081e17942f585e30c8a16742e48b770c3a174422b823717ca0ebc1798c4c812b0254458809512c608bc064809503f226a4026824500620dc419c817504920a9c4e184d517d6004c4128829130a026404b89c10a6e2c82153c11b17d6270a124c095019226a4124824b1361092611780c9012a07e412289c308f20a9c3b0424583b2270a0fcc0950192057e4d48c6913650256064824502be0254463409988f20dec0288c3b07ce31740dd85ef024d02564b9804d067200bc5a285430a8215142c485d10bce308c62684b3086227540ba84ed002207e411d8099012a0e141fd839b0bf216dc12481b1030913b62ce8b0c889f046c5f5415f82be22ac11782450192113c0af88bb007a0dc446b817506c6076403c801311b20ffc1be85e50b3a17241a0840d02b22b14046415f848a113c064822f0066182c4b2861717de17940d5859d13022c340ec847902bd113e12280c909da113c4b944ed889e182c463444f889e31a44b2444f8c161362165c41708222d72064c0c912c60324458822f019229c44e18245005e08bc0e88043037e04340648591136620a41658985024e13b429f844e89db0dc419c89c10c26154a165c9b3037e07442c88a71023626c4537840d15ba30ec4e089c515ce120420383f90ed5032616588ab059608bc5388981048a0b2c0bf8bd10bca178c2f385d10a8a308c626843112e61724026820f00662f945e4834117de032420981b512b61652165c22f048a29c430588d7045e09140e885c5008606fc305834d069616441b882cb024e05dc1be85e50b92231c2d0805109d9168601e8b3315ba2cbc10f808d0f620192276c3710672235463288ac859717141a7834b03a2164402185a11876052c45c82cb008e023c152839503ce072c27683448b43231c2d0803d0a7d16860df8add032602340b981e7039214d451d8c3289af179c5e843f582ea135a122c24500bb277c43c805c848b25e4468822f14e228cc50b802f0a7e0912165c11b02962d5445c424592f226f411781bf0086074456e819302e60064122810d045e29c4519822f06e20ce42e2834b011a079c2c88879059630ec1f3821f024d0b2e07d8a3105963194505811b13350b2e0e485a10b7a0b2c51a422f845e1d3c48c43a387e20e8c1fa474f845e23441178979170208bc4de444f843e2b741f3c37b16e908be11788a1089e08bc1f3444f91ea08be3a7844f11560dc41178aac889f00b4227474f8a5e22c2216c04d0bca178c2f385c90ba215141a08c2300b6103421681ab0899182e0268b450a8a179c30b454f807e05762a7815c8acb0dc4628452f86e214ae0168c4e890700c40c3444f830e0f9e0268bd10bce15145a288e4826704cc27283c707cd0a9e13084a916ae098412c8295089a120c1348434845f2bac2f2860b11b1070e2f882a501f106665a280ad97062f4202ec74f142e066402e804116d228ca02ec9bd11a228cc1b181d900f6)) (q (ReplayFast.packedGroup 6 0x283229fc53f12e2264c081890c851f266c50581071231066e0cd86a9051e123c31b454f940e13bc50f453f8a7e239408288ea8a7f043c2ba425380a607fc044417d84a605f2294c03315122aea286c13501090f6e1b685c70b9629242e885e716e62f341ed837e8477138c2864239847208ec29b40578062015a13ac9cd0552261a133c1230a51071613a8267038914ee2e48b9881af013406b452986c60784607442d852a300a0c5c18b16ad109e216877d084e1e02288cc11170a2d3227fc03114b110b6281842c80bb054c02e44ed867215aa26bc33916ed126e1bc862c835304840d4430b813a0c2a128c49b04a113560e98bde897f053443f4189807a0622043c1fb010d0dbe02481fb178d094e1b783c704a618842a683db0c3512260fd8ba088fb04742c8443386da30741c040d786ce035a042c379010910b63be842d084f1474213442d8a2a1dfa213c5230f0d028e01780a28737046c2e0438b82960fc2175c11b17f50ba60988b7284a30a0c054825084ab011412b819684871cfc3a04241811a0c3c045404b805a012a11fc57f0b4a2b7a10dc0d110b9085e5558c22839f0c0427340058ff60db41218bbf0bca001410b881480df053422980d1090e121411f823d064a073c175400595d60db4036806f000a03ec520421795d601b40028b90829b053443041e98006295a0a6c88d029a07a410b821b0fc2034459f811d0242054210dc0d10fc2044c59f4217847a07e60e981bf084a00620a6c88d029a1eb410b81f9081a00cc12a834105d22a4c3e24217884a07e6120823d0716011412281970356077c0fc879d0f1a00e403685550b5a07b410b41f981a200cc5f78bf10ff21f6442387a9156e07e4438804703ce086a1c5c38b0f3600cc12a87c5030e20c21c5c03f04aa0ba6615878d0f9606bc0f681f884ab0344126c23d0486010412a4245848208f4022819484670d8c53a41f9842e16a42d5859d0a8a18a402d414d871622341a8814d03f20934138826f040a0cdc0688241047a1e343e587d906d62f4421281ed17de17942f585e30b6a06ac30e85d1032a11d4626801307be086c3f241f986a20934174414d84e209bc102888d06a20344243823d002e29c45c7851106d60e042f285e30bce17242e88545067e0ca40fc824518463094259814d01521cb20a6c337046620043ff814d10050e2e3d6836b17a2178c524863d0ff50df65e88b8515ed0d46019803d0f290ca60908bea85d31e343e587d918261f12126c039030e21aa124cb350bc9054641d881510ae0544407424590a620c44038151102106a611f823d03aa06a20fcc1f90f2906a619282e8822b075c5d7405580120152078c23f048604ec08a80f0831f2afc10b4151847e08f40d440ff847e090c32f40d181fe0544107818f01a201d4101cbd10bca2bac55d87a0831f063c57585e5049220920c7c151031e03fc107806f173e03ec41d81dd0499068e019842c831f03fc4128857062e083c0c7826f04ca0ca40d1845f0e69063e07f8825031e083c137826506520b2c38b418f81fe2094107826f04ca0ca418b871682a305443f0415f862e19620a8c0ff041e063c0a8824503c2057c3cd87a10f6601d43c981eb1609057e07f818f02a209140f0820f02be20b403a835082bf063c5e180ff02a209140f0826504e2083c0e281af02be2fbc42d415f82ea06bc107827104de01d463b820302be1ff2122c7ad04ca09c407f820f031e0714122883a86a31fcc5e2832d83d62e82122c1af0e0d054607f818f02a2083c1378265065209c40e28245103620ac0d7870f05970c74508424581fe063c0a8826504e2083c0e2823f047a091418b8819035e1c2c15d870c848b03fc0c78151041e09bc132832904e20714122870e82a3083c1378265065209c40e28489090a08f43cc879b0f3e0c5c38b815103461ccc230842a849b09bc132823f047a0cc41744245835e20ea0c7c0ff041e09bc132818f0652121c2428a71049a2074122884e849b29c407f820f04e209bc03a820300c6010c1268aaf14e2011c0c780ff041e01d4137826506520b2c11f823d0e3a1c7c39082bb17421fd2165c20f04de09941948487090a07ac3f882450fe9093607f820f04de09940c7832904e20d54010824d03be0b2c101832d047e08f432b86550cb2194c15d82110f3e214c0198bee865b1fdc42d82f386da307430b42cb81fe083c03a808d103a213c0f38c6c849b010c5588078831f010c11e824103b6063c0cb8443087e0ae40bf823d0e86093439442a7948a2c32122c31709fe068e11f823d0e4e1cbc15f873882bf07ac38441518e1e060c39340ff8346034641287fb02a2034407f806f02a204c406880ff0a9a29245b989610f49054640a80d102a203ec122854d14921eb4024815f12c1091607d806e81a3091452482a706da1eb4024815f01a109163f082a70a82091440a87ad022e01245a2880e854f1eb4098836d01a229242f18249836e224a117c1d1008608ba122c81502a309bc139823f048603c40a88c3e82bf2d34097823f048620540af88868347068c41241f9847e08f43cb879b0f3e06a612582a90e49068e425805d10d505f601a8bd282f70f4445c415f87a203e2094c1e1181904360eb81bf084a2f7c1728018812b019448a800d1425019602e88b100ca02540208b6900ba) (q (ReplayFast.packedGroup 6 0x5f6517815d11b1057e04d80af11ee245c02e80af013623dc508815b940a0c5c1978658815f02bc51a415781362712068c55b0a761572057c0d1140a006c5b480d1140a0d342e280ae81df1a8c15d869e815f0344502809b069a006c03c807703aa284405780ef0376195c32c827102ad02be0688a0502be0d3400d807903aa284403b864d02b6195c05781cd0cb1055e32a82bf02f902be0ab82bb015d056e04d80d1140a057c1a6801b00f2075431c821d02b61962057c649015e195210ec34d003601e40e6c2270ccd056e326835b0052006c0108355004e056c0ab802b075619220ddc34d003601dc0778657057a05f6240866a82bf0344502809b1376271c0af80651261057e0fd809b136a0344502834d160a17144d540d181362714510866701a2083c23d40d18136083c0af809b01a2099c44a82ad081a28bc1b38c31007a260a0afc32f02be28420a0c1cd0b2606d204dca21047228140a0809b0962006c5b48920828308e4502834d003605045d685c5142228f407f89ea828308e451a809b0962086c4928a050962245c46f804f0fde00a400d88a3006606ec19f85a3068205f447f840d099606fc0ca8acd0282193a0ddc91706b60d541ed8513124505f6502841511fe06fc327840f02fa066e334818d888a199a0bec7e90fda13040cd863106a216da0a0c4ab0942196c334819b1741026e11c8a05069a00a400d802106aa2e1c0468a7d03ce026c0a08221044601e40be843d032505f62e0801f160a23fa0a0c09b00420d5404681e7047228140458141043605f40c681bb112e2c1442041bb80420d5404681ff067a10d412083090376098a0c6c02106aa02340ff833d086a00a400d81bf097606542268299061105f604d8239043628141a6833d02fa10ac2e2818d0fde003444b418d80420d5404581bf011a07fc0a0824106120c9c629818d019e173a0bec02106aa02340ff808b0282090423f84a9093e0c240dd8327019e0a8a04dc239140a00845c38a7d06aa022c09d8141146a086c1ae834d00362da4285809b02fa00fc10e840d04560d044768917124613b42e3422b807e2ce210ec47900420d5404681ff067a10d41ae834d08ce087425d844d09920c220bec9dd12d2263447f88bd13da00d4081817c813708e4502835d069a142c00d8b69146a054c050822b13ba23fc04d88bc845708e4502847900362da40108355011a079c5c38a7d011604ec19a82f511da248c0ba822a85eb28144d2835d069a0a042cd8a11081a0bd211cca3511b228bc5108033066a0d9c02686671862185c5f78217096a11142f185e70bda06cc2598409092e19a42e88545047212bc5d58bc90c6202ec1a884bd0b6517064928a2318a228da135c26b152d16fe01380f305a203e226fc13f09bd16f608189728b730f3c21045b791be245c5258bcc8b5f0b9c2eb4495866e17821c5c2d90526089459d42c78d76148c35c428387a20dec1c540238506029424a82c714f500560118015016104e606e81388b572d7c04844f391c6040c47980fd11d1036e18c80da85f30be42ff42f789e60bda2d4c1ed15f516061b68aa48aff2a8c5cf452d8c322bea005ca490a5a002c5b741038afe040c4cd457f820600d40c38998849f02ac12744f389e61d9c28a876489e7147428c877085ef1dd43b485230ee50b8617080b28247048c5fd40e181c214b2156c29703c2133214bc4f309ea2b3212ec4a704b902be057829682730bdc15681390b0216e22bbc5cb0bce2efa153c1fb054e2f1a1e9caf5027604441ab83d28a27171c2e5857b0bce0fdc275418f831e2ff225fc5e5090f16745fe4485881a166a0f4c1e900d90fce021807686a3123c1c3860685af0a642508af916ad0ace1e783ea84e70b942e1427185ae30d212fc4a1160103be07782b2849b128414c825e848b0b64195421b80de2182106c2df09f5080e1b885e080df01bc0a688748353076458e415186f21782037c06f10e903fe0ba84150b461cec53185cd057e2fb2037c0d11096080c037822f002e06a4126815080df212c068801f00de31a43e2406f909601bc42580d1003e080c3c6803306d60cdc138826f04ca09cc3e88a6f037e1034639824500261edc5c380ff0fca15dc2df42039096034400f827104de08342d4822f040631a43f94203800a07ec39141338a0a04ca064c165011500162bf800508f212fa04ac03b07e90016002886118d220ea002c57f000a08bc04a80c90406007c3ec40c98afe08bc0028095037e08f41b88203003e1f743c6803314de103400c87eb04421ee45c787e50fa203243c7420390ba080c3ea400590ea15fc00280d1045e09340d4814d08a6121c242823d09f20d4410d8863100a20b4277872a86a305341a88415105620fc1f9851286a30d44537814c87e70fcc63340058afe05340688005003e16a63c687b5091301242444005800a1f522d0c02d00da2bb45294219863208622bfc57f10e916565338bfc8aff0534229847a8aeb2afc10a457188aa2a6c52f42fb8cda1474334421b843606a442741cd85f602e453b40e38b3a05d42da801101c607322b7c303044a0cc2260c48f09810426084890e8ad70db43c5410992e604244d943ab8756101a266c34d06ba11aa029c05301150bfe1ee82ff09990be632182f88acf0d8c23143f186960d3c1f845539342) (ReplayFast.packedGroup 6 0x149c37741cd839a1b9c28e86e2839b149c28f86f68377146c36b4197832e069e07c8658832f065c0d380e181c2012a0d3c04b0a4a11141dc86e0832f192c335802309020b9c3284195893a18320afc3b1016503e607c866682af0b74328415585b2299206ec0dd02aa2612094c2270ca103e63288227004611ea064c01b004e02c41d980b68123180c34440798b7a243a011c02302ae04a2011c07901f2008c04881570192098c1818ae50add0326025815f019206540cb86e70a2a1b920cbc51b0a421be20cac6f50dee145c37140c980420d54064415f80422e1c3c440798046024403c81ab08be11740af8c050c06275207cc023000a02440ab84b7053e03e422f82971676098c077869c81f3008c25b800501f2131c56640f98046024421d835d069a11ac14f815706b6008407c82cd09ce29fc3c48b870253081c077865280470d741a6819508c6110401140f9853e0d741ad8a9f039e0caa011c35d069a06542318423084a024407c81570676069c0948023039a107a011c04b0376008c197825b02d2065a094c07902ae04a20e6c27904fa08140f686b680470d741a68469059a0b6c16a804b03760d6c27383070662054c0b481650de21b0c33b86830d0e02e401141a786ba0d34234809102ae006c1aa802704da099414e8293159a065c16d81e10646019c05884f30d05065e02581bb06b60d3400d8027065e2a540b280f3016201dc29f8682832b1944048815705ba065414f8b3b04c603bc35b419582ae024416e824700f206ac230833d086a11320c5c4a50725057e014801b1629024632c809101f3055c4fb40918122012c07c815e82fb05f437c851f0dc905f629285190dcd057e33585190cd903e6025809101f2149433540f98052006c0108027005601e4108815707d200841aa808b040e194a070c5230cd1024603c81570096057c048823d094e038407c8acd09b609a207cc84506322142070c23d062a06ac171829704f209f4422820515d1024603c81ab02ae02440708129052e21143d181af105d038603c81ab0122055c070815701f2012a0afc4b7093a01e40d580290992057c11e829716ae109410a8af882bf127425b80790356055c229804b0036009c1da809107720efc05a8271052e2b3407084db0632057c4b5824b139104a642187a1035e20b2070c9ef118206bc4e640918052006c212819480f3055c02580790122038409483b5031605f434884470db1062e25b8029047a0a5c5ab842503160b5c22f86948317062c151417d889612dc00d80270d1a065c34983bd0ce202d4054817d063225aa0cbc51f17461a6a0bec96f100a0a5a094c09100f22e8c09480e1012201e4229804b067a05f422f81a70d5e0a2c28e86eb0dda123420485fd083105f61ae834d08ce065c377412981c20244025845d02fa0244229833b0972136c138841e81c3038435180e10122117c368409181c2012c048812908920732048c0e100960874222869480f303840ab804b00420d5403c868f0d16078c34c82390a4a1a4c1f4809083c701e434a807908be1a22048c09101dd065e291851d0df2117c379407981c2012c03c81970d6a078c094822083c7012c0f186bd09720a5c137820883c7147435b84470d71065e03c80e102ae012c0cb81e304ea12dc14b81ed1085078e0ab802106aa12e40f182970122210c0f587f684eb09a436886d7087211bc367426984d21474377845f0d5d09a6379845f0d61078e1898208832f03840ab804b00420d5409480ef0122065c0f186f50a4e147437283e90df1078e02582690a4614641f486f6832f012c36a86d30a2a148436b83e90d9901e60708157009601e4094822104c603ba094c35d069a111c221846281df27dc0f5894680f304a4025815701c203bc1a6801b042a01e207cc31913ed03be1ad802106aa009c0f182a3032e1a8c357842d0a4e147435386b10c7228fc35080f9012203bc13a89ef128229a4485421588be199a094c0e1009604a4333845f0ca104a6212835d069a118c223822281c3055c1ae835b069a0cec327829b02520384195827904de0c1c18084e7083e112423140e18c9e04a40cb831502ae0d6c19a802703ba0b6c16680f7053227244e88987055a07b41b882150d6619fc07085a68533009c3278129032e0b341ad82db01ee055c14c89f3131e05d415682bb04c624ea15dc371009e07ec58886b301ba19fa156c30315ad0a6618a8bfd03da15d20cbc35d069a11a421f84cc8253193c14d81570052006c14c832b05be0b6416e81290d5a001422e8297032e21144178a8d0fad0a8e1ae834d088e110c233429986060c1c333845f08721aac358846f0d3909c60a6885c84d3148c29286e284c700841aa808c848f09a453642398d32146434d422b8972136c56642238cd619a4291865884430b1c35a421d8d321a3c2918696839b1bc437785230da106ee37086f10a421bba0bec6f30a3a1bba0afc6c10a3e1b220adc6f30a321bc20abc4790ccd012e0258650815f00a400d8021004e00aa025c15f11b2012c517815714422d1c2a885450072006c013815d17022f6c5dd80c1071a0b844be409b86b616fa025ca3502b602bc04d817d1226252402588ca82fb02bc258892082bf02bc490409b815e026c47b89b5048e24ba0adc09b138a28d40af809b1422056c0be805d1429))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc61885e5035610345cd40bf8062304a055c9b901560d9c4d989af00ea185c60e892e817300b401988f2815726e40558031182626ba055c0ab137102ce139801881630d9c30b8c31096a085c2f185e7092e10242e88545083631346128605017604e2055c45306ce26cc4d783810066085c2f285eb0bc6179c61884b50812135c30e85d10a8a125c0f6841b189a309423a860501760f7c09c408180920db42f185e714921514041808117722d2c0fb81f301722942054c1ed035e063a052c111181502460f6819115f501de00b89188097091c10540298a122aea013c4870a85008e1b384eb16fe0d1a010c36703460dfa00dc0230772006c32d8667000a0084252822b01220bec025401b8122008c1dc83a70776006c144828b0cf1006e010801b004e128c33140278122199c02580270a3a10f437440278cce0014010822b087a1baa00dc6670042009c00d80ab015219bc05986728037009c050840d0cce0084014801b00ee1b1433c84a7014e1a1405982e504ba098414a819280ef0244025851d014a012c048851d00ed02963338005004219d40e7867c80ef0084053866d0c96195426d8272804f199c0028021004e19a403b80a5045501de02580910a3a19b2013c669092e02443338021098a18c42d88a8709320b0c07c868101661a92011c04b004601dc32c80270cc101de010849d00ee1982052c4a70ca90246011865880ef008c32c80210a3e199c0e6866c804f149c33440238046029401382930656008c0108027052603dc336862f014a04bc32d815b0c960d3400d807706b60cec1aa8277060a0c2c1d1864d074204a432e402781220084097865b094a056c01340a581220084097865b094a056c16c802780360cec01385f507250246010802302ae0cba011c20f0042008c037815f094a08ac336816506aa199c1148227041e008c037802102be129411580c90096006c0ad833d00520cec013851b0cd212dc21d83b7074a119424582b3180a02440588649017e195432580a512cd059633080c9825e196c0ad802106ba0d3419d84a50726032416c8c050a1612020afc12f0cb5056e333802105be2a0c32841398a02130a097c0210c6a19b4333843d025e198409c865308de10dc3324139877219a40af848f0356008411283030716056c32a81390c9209445408290825f012c28d819a817f02fc097415f8c9e112433340bf87aa0f6405f865c82b705a452a41398c9e19540c18662825f0f74326412987ca154a084c1ed03f624f205fc33b017e0e82080c35f0a1d03e62478bd481ef0c1c12240e18672080a01ac0350e6d037601c8340816f145c17f40b385ce2a0a057c0410c3d0156000805481370dd463a4079805e309a033c375097900ae0188100804319ac025818d00ce00a400d8021004e19a4290802a80cf0eec03c812f0cce019c0578129065e02cc5ff82cd0136192432b80dd0c9502ce03386670252199c21e84cd08f501e603c866d07d21932057c667088a02ba033c0670cb102be0338659009619a429080790052006c01080270056012c29080af01f6054c1ad802702ca05a4079864d0cda192405b80b30cad02de05c84d1058204e41ea8788815f02bc0b3864a81670c1c15b407980f219ac02585150cd101e6025844507721bc428b86e080cf19ac02580e107720882011c04b01f2065c0c5810900f202cc0118067016e25cc1d88208816f012c01181a7032e02cc03c85190d8e02dc11c867a816f062c0258109004603e41de806782fa1b5c36a85170d99008e0c5849d0166065c07d802306ba0d3400d8355090213dc0338214816701e40c5819701f6006c01380b680f3062c0cb80fb01f2008c025835b069a006c01380b3040a03dc24082e300fa01e40dd815b0d46147c353415b8036009c1de815e8167012c08480b3031611140ad40b3831612dc11e84a1159a04240cb80fb01f2008c025835d069a0d5436b86d50a2e1b340598a1f00ce13bc5034109831603e40ca8109088a1b4205bcc07016d06560c58023032904260c5819701f6006c0138223043a0edc05b8109032e03ec00d8223004e062c10e83b7016e1b1c0f186dc843b093c0cb80fb0446006c01380b10213012c0cb82c5044603ec07c8a07043a0bbc08489b303aa0c744fb424f832e03ec111801b004e02c433d86c7047302944b942238316065c07d804b06b60cf419d802709421e0c07b80b30443111437885250dc102ce0c5819701f60d3400d8027077a0ec4059824d04be2fec03c41cf894e08aa0c5c04b031603e4111418b839e062c01180f90096120417181bb0a3a1a8a0ddc23d094e08ac17186b0831706ec0c541cd8972136c0028acc8377065c07d801b004e02dc25280f90046012c27b80c909b607340dd86cc8317065c07c80230676088435f82850922120415c8ba50c6216c4127818b0d950886025833b0a3a062c0cb80fb00460d3400d848112e6082410e8077021108760cb80fb06b6009c10e80f7184229e210ec0fb069a006c10ac07700f1082636f80ab0d91081625384e1059e13e20e7c04b032e03e436981cf01f6008c19d8481040a12941c98209019108160118481032e0814104c2e30d5d081636d80fb0036009c36280b703c5073e07d801b004e073437184b909b6073c0028acd094a129c05b86db0d8a078e0558972839f) (ReplayFast.packedGroup 6 0xce4018c03117a106465948140810f025c019808707b604dc5f280a70ad50556019809912ca304c4b641418bca185a07fc0ff115a02644558097029a22ec46b8b3f065203ec461814111aa05c40d188a682830ce404d40ff917e026419c80ff00ea0ca40a08b87171e22b402381e7117622ac461803f012e0aa40ba81c6828303fc03a8329013222b445d88ab1186092c082803f0282070427540ff85e6229a074c113166d039e21989f681cb01d445f8433114d02b61e7816481330264056815511ad026607280690046026423e80ad1186231c07f88ba81cb02b4034802308a6056c0738bd10bc6292449f819b01ea04e40c840ad80d2008c0aa80ad032e11f404c80e9036a31a407289ce836b153c51041a582b6066e4a38c691271065e056815500d2008c0cb807f002e01d45f380e90926085c21784b317a21794059885f13ee02fc26b841d07920f2c304419780d2008c0a980a106ce2f442f185d11756179c2a285e50b92047449f894700660cfc1a08c2517de125c5ea80bb036608d208ecbd10bc6292457b80cb13ed02b60aa8069004604741b3814d032e005c05685910132283c0b88a1f134628e41e384950b4a1db44f44197809a01a4011818d140611f44ab8195854e27a20c6cbd10bc62924313895682ab01a41198022818307745ee40b3925601d44ca40ad80ea287a011c0ab004602b405988dd124229345c281b6816702ac0ad894717a2179c2a285e30ba217942e483670672229c0ca804d00662f945d58b4517920d041c680bb0182104c05785f7013e24aa056c067004602b448f8067004602b446e82f3120e06fc0fc84d508f2074c563822d06060552056c0ab14e2255c5b680ac8047019c01180b301562474032890707f613ac2f5861d03da2bec49041238066312a059c0b308a602ac032818d143a30442f285eb0bc618742e888c713ee0d9c19c8bab03da11b42da40b394e2065c50f40238166114c0338023031a243a059c0670046243c1ea817f01622282011c0b30046019422980e780ea231a059c023015602cc032845300ea04e44fb40b38166019422980750c1625ca059c06508a601d44fb8a0717a2076c2f286450b3a184412a817314ad008e01180ab01660ffc51040b3816629c446440b381660d8c50f40b38156287c059804d070a17942f3859d0a8a2d144fb897302462af450380e71329008e0118363032d008e055802307fe23641ea817f0161065e03f81a500e9008e0bf80ab09d617942f585ad0c3a008c0c680b3032e0bac45f83651185065e2e4859d02fe0d9c19c88ad0b6a22fc3d787ab07960f240738c61118610bc13388ab007a2ef41a08497164502c601980b081970bcc1b38bd10bd618741d78c69006630a4065418d80ca01d206bc18d140a0c6c4f8408186f60592011c04d06ce00cc275802301ae17942f180c50b9217445f283410a960d12033c067010102b61b381fd06fd02060ad808113aa02b40328946815b231c05684ff13ed039605c89ea810302ac0cb819b01ca02020d3c5d51799020610788bb006602040db89ea810320f441c80808197013c5e885e3174229240658b728337066c63481a580ca255a0cdc0651271065e03a818f032e039602785110c2e179407285c90b46235a0cbc075030731a44ab406780ce060c47e88a1009a019415388dc830702ac0c18065128e2db40db8a20830702ac03281d9041e11e40cd8197030630444aa89e70347013c1534183857206942f385450156229c49c8955009a00cc0d1805b07f6312c5ab840703061d7a0cbc197147613aa0cdc20f033606960278453054e22ec0cfc03301f1066e1ea88a7127203940db895881cb00cc02683670bca178c2f385c90ba215145f28341175630945a2841701c9065e2f185e7149215140c88267149a06564538c15125106465268942831f272c1798938831b0c5c165418b897e0e0a033c06713ee06164ea80a9118d019e1b380ab00ce00cc01f803d116622a444d838104ce17ac45a85ad06c9019e05586170bca179c2ce854502fa019c133818480cf185c2f385450bca16740338185830a06340268a5b168a25b2033c6170bca16740c5818d0142019a0c6cbfd117d019e1b38c310822185c2f385450bc6174425a84970672013452d8bef175630944268849030202ec03385f68317185c2f585ad13960d944e74185917625940628c2482fb241c47e8a5b114105a608289848037006c0d24167803613720b2c01b06c1057e575859d03d1056e5268b8517a1055e1fc821915720e0a0a0c2a902ea17942f185890b7630040c28211059102ae05588b0827307b45e88b7b0bca19142ce8ad508ad02e627780e8806300c42f285e30bce17242a28341067e016c0c080a2815726e405580b900ca24bc097c04d054d04a60408bd08197085c0cf8bef0ab20a340a040b98252032c47980b9030e26e2094c0cb025202ac4e1800d11e904a606580b90156083c4dc845301f1032e4dc80ab1352074410781bf13660d9c30b85e30ba22eac2f38545042e010c0268339006630c425a8c2517de103414680bb033a064c0da81730b3215cc05180ca81f30d9c61884b50c2e085c5f78409092e179c0ce854517260a3461240b396820d8c0ec850b037e13542128451016503de18c82fc80cf028c03384ac819301341b383390c2e)) (q (ReplayFast.packedGroup 6 0x80443c89df0c2a121458e40bf814e285a05ec1e70359029e01f83f90e8a08ec54280a70042233a053c37500660084618840d0ace2a9c48a404b83da057c296403f8042284a014c029007e012c05e89ff014e2784506817501b502f601f804b017a0ca448d40bd807e012c4a884711431012e01f8029017a02fc28281090652282c18c80c70f0a012c3c040c78ef21e243bb40bf807e00a44fe40bd807e00a42828375017a02fc0648109018e2ff2064c0c9014e24da064c0a708e223ea05fc3750a0a00fc4a280a70192274a05ec029017a00fe01f8955017e00a40f882070e4502fe014803f004227ea01fc03f014e02fc06e832906d20fe41c185e50bd616742d680f717fa24ca06ec36907f207c419483830bc6292457b8157118502fe014893f0052029c4e5836907f209241c1403f817e00fc4aa8471123900fe1fc836901ba00fc2bf88dc807f03741b483f90316037405f803f00520fe42c0890681bb029c49c8029014e0da41fc89cb03e20e0c2f580d78c3a2bea05fc0a7017e0dac1c185e515d6035c4888b9f13ad035e05f836b070617ac30e802901de2bea04dc097013500a601481d90e3103260fd8ad9018f2fd423a40298052029c06380c909622f442f2859d15b22372065c049054d032625888fc818f0dac05f83830bc62924063889f06de236a063c0a7017e0dac1c185e515d6178c5248b9f126a2c7c45b40a794e2029a01cc02d00722312053c0a7005300a448c40a78042029a05fc3f9143902f64fa890508e224f205dc9fd017300844fc40b387520ac204fc39d06f6027a053ca130962245204fc14515e500f601e809f014e28c2058c3cd0b7100f601e8a34815b1cc439f82430a4e1d1a053c3fd1379027e1ff83f91381021e09d80f280df282c02dc919021e25e201eca3b138900a62588a16804b0774014802504a900de0908b3e8063282c06b8adb1359008e0b384fa804300841b380230a56231a014c257023e2eda011c565004300840a98022804302ac0148037041e086c0108087006200f446e80cb121d00861b3802117a2178c2e8820f02fe00c419c81711142013410b8bab086224745e885e70a8a17942e485e3013e243c47585b500662f9409d83e107ae30c402d84970e061e9c1dc8704806f00a401b803100ea243a014c02108a605fc01e8029041e067c0534029805200de01880b9009e0cb44834029815600f4014803680cf114405640378042114c0bf80b100620d9c488837b028a10145e885e50bc617445d5839507da0f0426b4029807a114c0538033004205fc01883670c2e085c07c8bef096a30c42f585e30fbe1f8c21784310366125c30e85d108362eac3028399072e188c53b850703de11d2010c029006223f4010812f00dd008601080370052019c018820f043605c446e402180de00a401b80b3006202ec48e8479006224841fc802107721cf205dcc69010d02e601888dc816700a405340a3841e086c0b8406f807a00a601b820f01660034014806f168e0d9c2a685510ba215142e58be314a630945d980dd033a0a342048497172501be45d8029816600a40ae80b300522d1c57585e502ee13aa014c0b3015601bc5a3802906ce01341a283390a9a15442a285cb14a630945d980dd0362060405d8387082e028c0f2406f806e02cc2588b47041e01bc57585e509d605c40e040b3816614bc45d40b38906231a01bc037016600c430b85e70a8a05f2059c36718a200de05980370062241a01bc0b3139600dc0c340b3814e10044ea40a78062243a043c031123d00f64508031807a00c404380690046044c00b8099168203fa01ec08700d200c401e80230133044c2c8403d80d2008c22980b300ea00c404c8367022602e449f8929007a0e0425a85e70a8a03940268bc9014e081c23d81ed0e9502e60598453023a0392059c069004600c400b80e7128d021e0598087006201a40118017022602e459f8183128d02e601880690046005c04388a7010e00c40348023002e24fc05f80b3810e00c40348939002e008a043c069004600c40898087167e013c0ca807f0349021e17981a3139500c603480230062265404c8973118e021c05989d501ea02f2059c02f009a0d9c19c80e308ed021e018809912e600bc02689950672287c538832913aa0fd4503403180d2008c0188087008602cc5d6815b018e264c05c89a4818f010c11781d101320ce45e885e31892031c01e80970192229c0b888d4818f24a40b8897e8167021c0188453018e264421980b2818f114c03a80430132056c494893f007a025c07280c903b604e44a140878062021c634898a810f00c419c8087041e086c0638bd118d2066c2f18c4902e2279a063c03101961362043c45300ea31a40c7403181320ce40a68031008603ac5388bad0b2217144d18981141e03ec1a5834f012e235c043895702e2026c51c4087809a00f404b820f0672021c2bb8a3917ca0d04202838f0af615045e4805b018e05e40a040eb81d601d407fc18d140503ae5388031813200c4075895f1346262c0ec83291326092c389825908f2314a075c0ff013203ac4c08097067201344f48033032103ae01881d90a7100c607f803300622644609898a806303fc0268155067203ac01889e881d703fc0aa8197065203ac1e380b081d7273c082809706ce0ce40754197809a) (ReplayFast.packedGroup 6 0x4d4068808a8013032c1e3833702a215840fd8b3c8007032c080800900860224001805e80130ddc056800f01560cdc632808f026a0404031807d001201cc08680dd00fe1c0407681fb0e2200e4187801a8013003c0558135019a040400780ab0012164405d400b95f6036a004c11f01f203fc1bb80d70a1a016c005855b07860f14322800908ae103c278407d86ee02b400780ab066e319404781350202023403e8b4f00be0bac0e88109001602ea046c00f015604d404680cd969e017a046c00f015604041bb80ad066e3194047811b0212002c2e280ba80170c5c005400f819602b4046811f001e0402046c11f08a6033405d8085811a0212066c10101960f5404c81310132036c089811f09d2033408481d5064a3154176824d05ed04c602f8459023d0236046808880172b2c00585a681af14340f880d6823f047c097c12f166a156a097cb1f0111047e02f80e314e2040600080e681af035c2af40e9820203a41f5411d835e0472074c3cf09c60592046c50501d101e62ad81fb06f218ec046402f805e03145b28078811b156c526808c804b04fc08984df004a0c341f840e9809207c45fc402582262ec40744015823e095c00a802500ce1082088c3fd026500de09d825307a60444192803702d502a6054805e824b0b440bd81248253038407740f1964e017a061c2f901ed008e1b98033011e04c41748a910f16156c2ae84130186172401140d1809203445b94023867e17dc0d3400f811e008c00780f080470ddc047802300bd048e06a84e5011d042e02783730c4e2de4004855b035610342ce819302e62dc2082c10b02d1033627780da801f0aa41e38377012e041454c83490afa003c5f6400b8bba002a001c04900d100061bc81fb099e000c00080cc8243105422d834281e303d4084400b86f2002a053c0f1014d027e1e6809e80d30de4034411d862e084a034c1fb14ba2b62006c00d00d1043e006828e80df00340374031801a00c2086c00d10f104260068a0a81ff003443b40f9801a21ca07bc00d080503ce00689e281df003451440eb801a28da073c00d1231038e0068a3281bb003443a40db801a28d206ac00d1461032e0068a168173003450d40ad801a25e2055c00d13790296006899e812700344c4408f801a266a046c00d1199022e0068a24811300344684083801a22ba03dc00d13c901de00689a680bf00344ef4047801a253a01fc37903f60aa40a4808280470f1c011403984ee09ea005ca49001500260f5800908a90086154823e801b00fc01088cf00720034107807500420df44a640398042233c006803308a60cdc1b58bd1007212d42f285eb0c3a16745fe8497008e0e242da40478b3a07b411b804680a306842d5404781aa16d423a847309a61024591403781260292011c137031100661b1806306f6019c0a5839b02f60ad4047400d817200640068023007e086c0238021006e28b40558a2b06c607645b483fb0246304403d8013008210342f680fb12ee16140628159182e058201bc04706d6008419b8017145a28ac4cc8233167e00dc1e3897701f617a4504404780a20dec010886f008e28b41b181d916d201ec009804104820f9c61d8127064211e460c4047970e28b40098b6880330034011803f0196011c00c80db0b22046c044401986d60cdc10d80db00ee164408b85c506960744019802110de2f4401c85eb0bce103430e854516620234120808b187a079c0ff8147037a11d400c850304be017c20380ad145d01de0108076808f008c0658021001a00fc10d886f008e075406d803306d62f4401c85e7081a151410f80dc808f011c10d80db0b220744071404780422af461d8047015606644bb40e3804221bc093803306d62f4401c85e7081a151462c80dd96620f9a06dc02118d2276a065c00d004600fc10d8171002e0226010833700ef28ac4cc83c70851008e01f800d00ee022403180dd06c611e45a081f9084a135408684a70352008a044c08900422532044c0210196276a03bcc69006600844a6886910da04a2006c0db001a00fc03b80dd0112038a072c029145d038e01080ab06d60c7c55340dd804228b206dc03f0962122446e400d807e003403b40cf82ea2b6401d8532818f031c31540cd961e020a015c02b03ea15b2064c0410621031e527876c817f0fdc07d81628113008423c8bf313b605d455d85550a6a07240f3811514121db44cc813b0111006e143801a814f0c9409d859704a6033c0a1801d0279022658685f103ce0a94044808f003a191a04dc1d906c62da403d8041024d024e15780cc81230cdc04d4085810a2812043c61917d100262b8860f001231e2042ca2100ea28d44ac837d11b1016e19b805b0a19002e005849b07c6021203bc021122901a64ef824b12f1016e2b0815080970de45b34039806630c2014c029080e00f439e4029805228c40148021145500a601c80a7009600a405f833700ee29ac1ba80908097012c01cc0a713fa029c0148a170072016c5f9807714160cdc53583750ac614d44cd876d13bd016e1948918807300a40538a170072031c5058069066e0dd44688a25009a2fcc4ef8281133604ec04383c115ea016c0388a8f0aaa024c29a81c2810f04ec0ba80e1035a2c1c2ab81e70126189404780fb06ae021a063c029014e086c50b81d7022a2fcc62981e703fe))) (q (q (ReplayFast.packedGroup 5 0xe7c58b83cf0372028c06e837b02a60f5400881c50542003a008c74d0eae1d243ae80110eb609cc3a8801301ee030c30087530c660b4c5b584fb098e1d62009c51b0a3e1d643aa849d0419004628b8353016d003e028827e801b01d4065400b81ce040c056400994ea001a002c11902dd000e00180070466001400480ba8007001c11980ab00060014044800d001629c4049400d8a7a000a003ca71000a000c00380ad001a032c4c28077020a0cdc3b6824b012a167c2b4858b00aa020a006c05f015a000c00680bb0002000c00282b903b22da4009814306661c54047400d8076092c04481af148e16542c340078006001415c800e800b001400c8000800b0d8c53980050002005c001801103be0224003805f035e02ea003c0cb006602ac056805f001a001a008c0050002005c00182b90062101c01e832f0ec5001600080170045000e001810906c60004031801106f6019a001c00506be0d64000810906520044001802380ca022a001c08b01760ca40658089009a099c05680ab018a00cc1b1806300b2150c2a085470b3a17442c180db17fa2f6418e805f072a2d0405f80028023000404483630652099c00882eb015602b4045805f00ba013405d80271689001608480010112099c19481e106c6018c22780050046004606580ab015a022c09180c50af21514612400588d613d40128467000a0dec0b283cd019600cc19b80ab015a0434047808b018a122c04b8371009a30942a18541002217440b9840a804b29f405580ad011e035408880da804702041e680dd021a107a00dc1ed0e21001e0038a46801f04240448153024e02b40478b410056017a005cbfd03da299c2d3811c800f03142c6858f09fa15242fd800700ad000600080468013099c04d40018116047c00080891686017c08081f115ee157c2d680db043204240ed80430215000e07481648003040400480030212022c044804f000203540fd803f149a023c2ad855d07a216742a281cb0a620a940a780ac8013000c00080d50156101401280890092023c01f81088007000c00080bb01aa02ac0ea840501ea0094064808900be032c04780ad00920cdc04b80ce80070224001811b06f2012405d81d5019607ec03c80690c76172402f855d0a8a00cc17885310159000e047812f00be02240ed80430002047c024804b0ab615742a280cb066e00cc00180230115000e030809701fa2e340174001823e114c000820f0109000600080e70006010408f80bb0012023c065800f015e0e340058099175a036c02f810909de0482005c089015618fc2af81fb0c3a002a007c0030012023c065809d022e010404480d30156) (ReplayFast.packedGroup 4 0x82009c00b011e0224009804d067200440078009000a29f400683c7002a031c0844015811200340168175002a04a42ab85a50a6e01c406f85f0802b002423c80bd0229004e0088009000a03bc23c80e480230034004801f0195003e004800501a900360008023001a038c007805f000a002c06a808f01960f1c19b841506ea2c22007c0e70012164407d800b000a03d423e810901aa02b40658091011d003600180e680170004004800b021a029a005c00b0002002400b80e68017036c084800b00120014056803501c611e4014400b8002083c10d8009021a00da004c023000100160008145000a032c073840501462b840038074800b0034002850301160dc40af8086800b0514044840501460fc4002847b00120034073808b005a032c0078b2700d6002c02f400f8aae101458b83c101c1003605180ba800b028c05d8089000a003c0d7805e800b051420283ef01460dec0028a7101ea014c5c780750902046405c80b3084d00162028b17079e05141f880dd06be0a0c0dc80a3001a02c4002846308ce09cc17385af0256011406980b5003a2e1a002c405028a028c1bd8053000a2e3a005c405028a027c1f880dd050606e4051837b01f60fcc087800b01a60054006400f828a10141f7800f075a03ec0a2840502d9003e0a2840507de)) (q (ReplayFast.packedGroup 3 0x2414e80d8800300040964015802201ba009c0ad0023004404540038006003e00780ca8023032c007800301ce022400980110019004e065800f18120224006802d0672028421280ff06e22cb4036815f1776168429485550ba60e240d584970a6a2fdc1c880c1174e10bc2f981090556176a008c0f103090006092800080130024135400f8002002403a400d801202ea005c32f001300040048005002600540058bf3005201ea005c015002600440078009001a002c05280f3078e06fc1188109020e00840944015802600440078009001a002c23c80a501de03cc07583c7037e04a426b861915f6079c3dc8109020e) (q (ReplayFast.packedGroup 2 0x44000800d00260224002800301550016000800501aa1414006871b0f0a006a001c31d018a1c5c00486fa80030004044800d0022003c00380030212005418c86fd002e0014005401781aa14143c486fe800700340ee80a88003022400180e70022000406a80fb0c82155430e85a90019000600280008013) (ReplayFast.packedGroup 0 0x1b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17720 : (runProg 6 (evenMask 217) (s17720,get4 s17720 0) p17720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h55 h56 h72 h85 h100 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1182,(R (R Z7673 u46 46) u110 110),Z1182,Z1182⟩,(R (R Z2458 u44 44) u46 46),Z3760⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6625 u104 104) u128 128),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u27 Z1396 27),(R u121 Z2931 121),Z4160⟩,⟨⟨Z674,Z6971,Z674,Z674⟩,(R u91 Z1580 91),(R (R Z3210 u110 110) u128 128),(R (R (R Z4769 u8 8) u22 22) u72 72)⟩,⟨⟨Z887,(R (R Z7280 u46 46) u110 110),Z887,Z887⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3465,(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6319 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1231,(R (R (R (R Z7758 u46 46) u98 98) u110 110) u128 128),Z1231,Z1231⟩,Z2574,Z3830⟩,⟨⟨Z459,(R (R (R Z6725 u46 46) u68 68) u110 110),Z459,Z459⟩,(R u91 Z1428 91),(R u121 Z2976 121),(R Z4324 u22 22)⟩,⟨⟨Z711,(R (R (R Z7026 u46 46) u110 110) u128 128),Z711,Z711⟩,Z1643,Z3276,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7383 u46 46) u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2222 u99 99),Z3522,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6400 u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 (R u100 Z2687 100) 116),Z3875⟩,⟨⟨Z565,(R (R Z6829 u68 68) u98 98),Z565,Z565⟩,Z1510,(R (R Z3073 u44 44) u52 52),Z4444⟩,⟨⟨Z755,(R Z7118 u98 98),Z755,Z755⟩,(R (R Z1735 u36 36) u38 38),Z3351,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),(R (R Z7474 u46 46) u110 110),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2276,Z3613,Z6043⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z6546 u46 46) u98 98) u110 110),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1358,Z2797,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z628,Z6905,Z628,Z628⟩,Z1543,(R u121 Z3138 121),(R Z4660 u56 56)⟩,⟨⟨(R Z799 u8 8),(R Z7192 u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1904 101),Z3390,(R (R Z5439 u22 22) u56 56)⟩,⟨⟨Z1141,(R Z7541 u104 104),Z1141,Z1141⟩,Z2395,Z3670,(R (R Z6078 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6201 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z7699 u46 46) u99 99) u110 110),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u57 Z2490 57),Z3780⟩,⟨⟨(R Z347 u72 72),(R (R Z6655 u46 46) u110 110),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u27 Z1400 27),(R u121 Z2943 121),(R Z4256 u22 22)⟩,⟨⟨Z682,Z6977,Z682,Z682⟩,(R u91 Z1590 91),(R u55 Z3226 55),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R Z908 u22 22),(R Z7312 u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u57 Z2070 57),Z3489,Z5878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6328 u46 46) u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1245,(R (R Z7773 u99 99) u104 104),Z1245,Z1245⟩,Z2585,Z3840⟩,⟨⟨Z475,(R Z6750 u68 68),Z475,Z475⟩,(R u21 Z1455 21),(R u121 Z2981 121),(R Z4348 u22 22)⟩,⟨⟨(R Z721 u110 110),(R (R Z7047 u46 46) u110 110),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1653,(R Z3285 u56 56),(R (R (R Z4834 u8 8) u56 56) u72 72)⟩,⟨⟨Z985,(R (R Z7405 u46 46) u110 110),Z985,Z985⟩,(R u108 Z2255 108),Z3546,(R (R Z5999 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6469 u46 46) u110 110),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1321,(R u116 (R u100 Z2692 100) 116),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z582,(R (R Z6845 u68 68) u98 98),Z582,Z582⟩,(R Z1521 u22 22),(R u116 (R u108 Z3098 108) 116),Z4468⟩,⟨⟨Z764,(R (R Z7136 u98 98) u128 128),Z764,Z764⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3357,(R Z5084 u56 56)⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z7502 u98 98),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,(R u37 Z2294 37),Z3633,Z6053⟩⟩,⟨⟨⟨Z247,(R (R (R Z6577 u46 46) u99 99) u110 110),Z247,Z247⟩,(R u91 Z1380 91),Z2803,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),(R Z6922 u98 98),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1547,Z3158,Z4684⟩,⟨⟨Z822,(R Z7214 u128 128),Z822,Z822⟩,(R u37 Z1960 37),Z3415,(R Z5463 u22 22)⟩,⟨⟨(R u21 Z1150 21),(R (R Z7554 u46 46) u110 110),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2418,Z3692,(R Z6097 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6258 u99 99),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1206,(R (R (R Z7722 u46 46) u110 110) u128 128),Z1206,Z1206⟩,Z2551,Z3811⟩,⟨⟨Z352,(R (R Z6664 u46 46) u110 110),Z352,Z352⟩,(R u27 Z1404 27),(R u57 Z2950 57),Z4280⟩,⟨⟨Z698,(R Z6996 u98 98),Z698,Z698⟩,(R u91 Z1597 91),(R Z3260 u128 128),(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨Z931,(R (R Z7337 u46 46) u110 110),Z931,Z931⟩,(R (R Z2140 u44 44) u46 46),Z3496,(R Z5956 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6366 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1253 u72 72),(R (R (R Z7803 u46 46) u104 104) u110 110),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u55 Z2613 55),Z3859⟩,⟨⟨Z506,(R (R (R Z6787 u46 46) u68 68) u110 110),Z506,Z506⟩,Z1483,(R u57 (R u27 Z3012 27) 57),(R Z4368 u22 22)⟩,⟨⟨Z726,(R Z7081 u128 128),Z726,Z726⟩,(R Z1657 u128 128),Z3322,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z7438 u46 46) u110 110),Z1003,Z1003⟩,(R u108 Z2261 108),Z3564,(R (R (R Z6008 u46 46) u68 68) u110 110)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6496 u98 98),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1331,(R u101 Z2734 101),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨Z603,(R (R (R (R Z6857 u46 46) u68 68) u104 104) u110 110),Z603,Z603⟩,Z1534,(R u57 Z3112 57),(R Z4540 u56 56)⟩,⟨⟨Z775,(R Z7147 u104 104),Z775,Z775⟩,(R u101 Z1892 101),Z3375,(R Z5348 u56 56)⟩,⟨⟨Z1133,(R (R Z7522 u98 98) u99 99),Z1133,Z1133⟩,(R u101 Z2317 101),Z3642,Z6058⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z6582 u99 99),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R u91 Z1384 91),(R (R u55 (R Z2827 u53 53) 55) u56 56),Z4060⟩,⟨⟨Z665,Z6934,Z665,Z665⟩,(R u27 Z1554 27),(R Z3181 u46 46),(R Z4716 u56 56)⟩,⟨⟨(R Z828 u72 72),(R (R Z7242 u46 46) u110 110),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u55 (R u37 Z1970 37) 55),Z3433,(R Z5506 u22 22)⟩,⟨⟨(R u55 Z1158 55),(R (R Z7637 u46 46) u110 110),(R u55 Z1158 55),(R u55 Z1158 55)⟩,Z2432,Z3708,Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z7743 u98 98) u104 104),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,(R Z2562 u52 52),Z3820⟩,⟨⟨(R u1 Z415 1),(R Z6716 u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1424 91),(R u57 Z2955 57),Z4308⟩,⟨⟨Z703,(R (R (R Z7010 u46 46) u104 104) u110 110),Z703,Z703⟩,Z1621,Z3268,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72)⟩,⟨⟨Z935,(R (R (R Z7364 u46 46) u99 99) u110 110),Z935,Z935⟩,Z2188,Z3514,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6377 u46 46) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7834 u46 46) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u116 Z2680 116),Z3866⟩,⟨⟨(R u27 Z518 27),(R (R Z6798 u68 68) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1500,(R u121 (R u91 Z3038 91) 121),Z4412⟩,⟨⟨Z747,(R (R Z7089 u46 46) u110 110),Z747,Z747⟩,(R u37 (R u1 Z1672 1) 37),Z3331,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7455 u46 46) u99 99) u110 110),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u108 (R u100 Z2266 100) 108),Z3595,Z6036⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6511 u46 46) u110 110),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1354,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z612 u68 68),(R (R (R (R Z6873 u46 46) u68 68) u110 110) u128 128),(R Z612 u68 68),(R Z612 u68 68)⟩,Z1539,(R Z3129 u53 53),(R Z4608 u56 56)⟩,⟨⟨Z784,(R (R (R Z7162 u46 46) u110 110) u128 128),Z784,Z784⟩,(R u101 Z1896 101),Z3382,(R Z5412 u56 56)⟩,⟨⟨Z1137,(R (R Z7531 u99 99) u104 104),Z1137,Z1137⟩,Z2388,Z3663,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z6608 u46 46) u104 104) u110 110),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u91 Z1389 91),(R u116 Z2898 116),Z4112⟩,⟨⟨Z670,Z6947,Z670,Z670⟩,(R u27 Z1566 27),(R Z3206 u128 128),Z4732⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z7266 u46 46) u104 104) u110 110),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u55 (R u37 Z1974 37) 55),Z3445,(R Z5583 u56 56)⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R (R (R Z7654 u46 46) u99 99) u110 110),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,Z2443,Z3724,(R Z6134 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6190,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1195 u85 85),(R (R Z7675 u46 46) u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2460 u44 44),Z3763⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6627 u104 104) u128 128),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u27 Z1397 27),(R u121 Z2932 121),(R Z4176 u56 56)⟩,⟨⟨Z676,(R Z6973 u99 99),Z676,Z676⟩,(R u91 Z1584 91),Z3211,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z898,(R (R (R Z7282 u46 46) u110 110) u128 128),Z898,Z898⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3472,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z6325 u46 46) u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1234,(R (R Z7767 u98 98) u128 128),Z1234,Z1234⟩,(R u116 Z2578 116),Z3833⟩,⟨⟨Z463,(R (R Z6730 u68 68) u128 128),Z463,Z463⟩,Z1446,(R u121 Z2977 121),(R Z4328 u22 22)⟩,⟨⟨Z714,(R Z7030 u128 128),Z714,Z714⟩,Z1644,Z3277,(R (R (R Z4822 u8 8) u56 56) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7385 u46 46) u110 110),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2250 108),Z3524,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6454 u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u116 Z2688 116),Z3880⟩,⟨⟨Z570,(R (R (R Z6833 u46 46) u68 68) u110 110),Z570,Z570⟩,Z1512,(R Z3074 u52 52),(R Z4456 u56 56)⟩,⟨⟨Z758,(R (R Z7122 u46 46) u110 110),Z758,Z758⟩,(R Z1737 u38 38),Z3352,(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨(R u116 Z1033 116),(R (R Z7476 u46 46) u110 110),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u37 Z2287 37),Z3619,Z6044⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6566 u98 98) u128 128),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1377 27),Z2800,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z637,(R Z6907 u98 98),Z637,Z637⟩,Z1544,(R u121 Z3142 121),Z4664⟩,⟨⟨(R Z803 u8 8),(R (R Z7196 u46 46) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1941 101),Z3410,(R Z5457 u22 22)⟩,⟨⟨(R Z1142 u85 85),(R Z7543 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2398,Z3689,(R (R Z6079 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6203 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1199 u119 119),(R (R (R Z7706 u46 46) u104 104) u110 110),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2537,Z3782⟩,⟨⟨(R Z348 u72 72),(R (R Z6661 u46 46) u110 110),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u27 Z1401 27),(R u121 Z2945 121),Z4260⟩,⟨⟨Z683,(R Z6982 u98 98),Z683,Z683⟩,(R u91 Z1591 91),Z3234,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z7314 u46 46) u110 110),Z920,Z920⟩,(R u57 Z2076 57),Z3491,(R Z5953 u68 68)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6358,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1248 u72 72),(R (R (R Z7782 u46 46) u99 99) u110 110),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R Z2592 u98 98),Z3841⟩,⟨⟨Z478,(R (R (R Z6758 u46 46) u68 68) u110 110),Z478,Z478⟩,(R u21 Z1456 21),(R u121 Z2982 121),(R Z4352 u22 22)⟩,⟨⟨(R Z722 u110 110),(R (R Z7062 u46 46) u110 110),(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1654 u128 128),Z3317,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z989,(R Z7410 u128 128),Z989,Z989⟩,(R u108 Z2256 108),Z3547,(R (R (R Z6005 u46 46) u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6470 u46 46) u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1324,(R u116 (R u100 Z2693 100) 116),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z6847 u68 68) u98 98) u128 128),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1526 u22 22),Z3105,Z4520⟩,⟨⟨Z765,(R (R Z7137 u99 99) u104 104),Z765,Z765⟩,(R u101 Z1889 101),Z3359,(R Z5111 u56 56)⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R Z7506 u46 46) u110 110),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,(R u37 Z2296 37),Z3635,Z6054⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z6578 u46 46) u99 99) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1381 91),Z2804,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z643 u5 5),(R (R Z6926 u46 46) u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1548,Z3160,Z4692⟩,⟨⟨(R Z824 u72 72),(R Z7228 u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u55 (R u37 Z1961 37) 55),Z3417,(R Z5492 u22 22)⟩,⟨⟨(R u21 Z1151 21),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2429,Z3694,(R Z6098 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6263 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R (R (R Z7735 u46 46) u98 98) u99 99) u110 110),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2558,Z3813⟩,⟨⟨Z406,(R (R (R Z6670 u46 46) u110 110) u128 128),Z406,Z406⟩,(R u91 Z1421 91),(R u57 Z2951 57),Z4288⟩,⟨⟨Z699,(R (R Z7000 u98 98) u128 128),Z699,Z699⟩,(R u91 Z1598 91),(R (R Z3262 u119 119) u128 128),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨Z932,(R (R Z7347 u46 46) u110 110),Z932,Z932⟩,(R (R Z2168 u98 98) u110 110),Z3508,(R Z5958 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6369 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,(R (R (R Z7805 u46 46) u104 104) u110 110),Z1254,Z1254⟩,(R Z2618 u52 52),Z3860⟩,⟨⟨Z507,(R Z6794 u68 68),Z507,Z507⟩,(R Z1494 u85 85),(R u57 (R u27 Z3014 27) 57),Z4376⟩,⟨⟨Z728,Z7084,Z728,Z728⟩,(R Z1658 u128 128),Z3325,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z1006,(R (R (R Z7447 u46 46) u98 98) u110 110),Z1006,Z1006⟩,(R u108 Z2262 108),Z3572,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6498 u99 99),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1344,Z2753,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u108 Z604 108),(R (R (R Z6862 u68 68) u104 104) u128 128),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1536,(R u57 Z3117 57),Z4544⟩,⟨⟨Z777,(R (R Z7151 u104 104) u128 128),Z777,Z777⟩,(R u101 Z1893 101),Z3376,(R Z5359 u56 56)⟩,⟨⟨Z1134,(R (R Z7523 u98 98) u104 104),Z1134,Z1134⟩,(R u101 Z2322 101),Z3644,Z6060⟩⟩,⟨⟨⟨Z293,(R (R (R Z6605 u46 46) u104 104) u110 110),Z293,Z293⟩,(R u91 Z1385 91),(R (R u55 (R Z2829 u53 53) 55) u56 56),(R Z4064 u22 22)⟩,⟨⟨Z666,(R Z6936 u98 98),Z666,Z666⟩,(R u27 Z1560 27),Z3193,(R Z4720 u56 56)⟩,⟨⟨Z830,(R (R (R Z7251 u46 46) u98 98) u110 110),Z830,Z830⟩,(R u37 Z1971 37),Z3437,(R Z5507 u22 22)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7643 u98 98) u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2433,Z3713,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z7747 u98 98) u104 104) u128 128),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,(R Z2563 u52 52),Z3823⟩,⟨⟨Z429,(R Z6717 u68 68),Z429,Z429⟩,(R u91 Z1425 91),(R u57 Z2956 57),Z4312⟩,⟨⟨Z705,(R Z7011 u104 104),Z705,Z705⟩,Z1622,Z3270,(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7371 u46 46) u104 104) u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2193 u44 44),Z3517,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6378 u46 46) u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u116 Z2684 116),Z3868⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6800 u46 46) u68 68) u110 110),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1501,(R u121 (R u91 Z3040 91) 121),Z4416⟩,⟨⟨Z752,(R Z7108 u98 98),Z752,Z752⟩,(R u101 (R u65 Z1703 65) 101),Z3337,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u116 Z1022 116),(R (R Z7460 u99 99) u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u108 (R u100 Z2267 100) 108),Z3599,Z6038⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6534 u98 98) u99 99),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1355,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z618,(R Z6891 u98 98),Z618,Z618⟩,Z1540,(R u121 Z3132 121),Z4612⟩,⟨⟨Z787,(R Z7178 u98 98),Z787,Z787⟩,(R u101 Z1898 101),Z3384,(R Z5413 u56 56)⟩,⟨⟨Z1138,(R (R (R Z7533 u46 46) u99 99) u110 110),Z1138,Z1138⟩,Z2389,Z3665,(R Z6068 u99 99)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z6610 u104 104),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u91 Z1390 91),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4116⟩,⟨⟨Z671,(R Z6951 u104 104),Z671,Z671⟩,(R u27 Z1570 27),(R (R Z3207 u110 110) u128 128),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩,⟨⟨(R u65 Z859 65),(R Z7267 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1999 101),Z3446,(R Z5734 u56 56)⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z7655 u99 99),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,Z2444,Z3752,(R (R Z6146 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6194 u98 98),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z7677 u46 46) u110 110) u128 128),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u108 Z2468 108),Z3775⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6653 u46 46) u110 110),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u27 Z1398 27),(R u121 Z2934 121),Z4180⟩,⟨⟨Z677,(R Z6974 u104 104),Z677,Z677⟩,(R u91 Z1585 91),(R u55 Z3219 55),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z904 u22 22),(R (R Z7301 u46 46) u110 110),(R Z904 u22 22),(R Z904 u22 22)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3475,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6326 u46 46) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,(R (R (R (R Z7770 u46 46) u99 99) u104 104) u110 110),Z1236,Z1236⟩,(R u116 Z2580 116),Z3835⟩,⟨⟨Z471,(R (R Z6740 u68 68) u104 104),Z471,Z471⟩,Z1447,(R u121 Z2978 121),(R Z4340 u22 22)⟩,⟨⟨(R Z719 u110 110),(R Z7035 u128 128),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1646,Z3280,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2252 108),Z3525,(R (R Z5994 u68 68) u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6456 u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1307,(R u116 (R u100 Z2690 100) 116),Z3881⟩,⟨⟨Z576,(R (R (R Z6840 u68 68) u98 98) u104 104),Z576,Z576⟩,Z1516,(R (R Z3076 u44 44) u52 52),Z4460⟩,⟨⟨Z759,(R (R Z7129 u98 98) u104 104),Z759,Z759⟩,(R Z1787 u36 36),Z3353,(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1036 u68 68),(R (R (R Z7478 u46 46) u110 110) u128 128),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u37 Z2290 37),Z3620,Z6046⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6569 u99 99) u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1378 91),Z2801,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z639 u5 5),(R (R Z6911 u46 46) u110 110),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1545,(R u121 Z3144 121),Z4668⟩,⟨⟨Z813,(R (R Z7209 u46 46) u110 110),Z813,Z813⟩,Z1958,Z3412,(R Z5461 u22 22)⟩,⟨⟨(R Z1145 u85 85),(R (R Z7545 u104 104) u128 128),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2401,Z3690,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6204 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z7718 u46 46) u110 110),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2541,Z3784⟩,⟨⟨(R Z349 u72 72),(R (R Z6662 u46 46) u110 110),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u27 Z1402 27),(R u57 Z2948 57),Z4264⟩,⟨⟨Z685,(R (R Z6986 u46 46) u110 110),Z685,Z685⟩,(R u91 Z1592 91),(R (R Z3258 u119 119) u128 128),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z927,(R Z7319 u128 128),Z927,Z927⟩,Z2117,Z3493,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6362 u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1250 u72 72),(R (R (R Z7784 u46 46) u99 99) u110 110),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2594,Z3854⟩,⟨⟨Z480,(R (R (R Z6773 u46 46) u68 68) u110 110),Z480,Z480⟩,Z1470,Z2999,(R (R Z4356 u22 22) u56 56)⟩,⟨⟨(R Z723 u110 110),(R Z7074 u104 104),(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1655 u128 128),Z3319,(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z995,(R Z7426 u104 104),Z995,Z995⟩,(R u108 (R u100 Z2258 100) 108),Z3550,(R (R (R Z6006 u46 46) u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6471 u46 46) u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1329,(R u116 Z2695 116),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z592,(R (R (R Z6848 u68 68) u99 99) u104 104),Z592,Z592⟩,Z1528,(R u57 Z3106 57),Z4528⟩,⟨⟨Z768,(R (R (R Z7139 u46 46) u99 99) u110 110),Z768,Z768⟩,(R u101 Z1890 101),Z3372,(R Z5204 u56 56)⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z7512 u98 98),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,(R u101 Z2313 101),Z3639,Z6055⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R Z6579 u46 46) u99 99) u110 110),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1382 91),Z2805,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z645,(R Z6931 u128 128),Z645,Z645⟩,Z1550,Z3167,Z4708⟩,⟨⟨(R Z825 u72 72),(R (R Z7232 u46 46) u110 110),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1962 37),Z3418,(R Z5502 u22 22)⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7560 u128 128),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,Z2430,Z3696,(R Z6099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6270 u46 46) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R Z7740 u98 98) u99 99) u128 128),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,Z2560,Z3816⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1422 91),(R u57 Z2953 57),(R Z4300 u56 56)⟩,⟨⟨Z700,(R (R (R Z7003 u46 46) u99 99) u110 110),Z700,Z700⟩,Z1606,Z3265,(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨Z933,(R (R (R Z7356 u46 46) u98 98) u110 110),Z933,Z933⟩,Z2170,Z3509,(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6370 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2646 u99 99) u119 119),Z3861⟩,⟨⟨Z509,(R Z6795 u68 68),Z509,Z509⟩,(R Z1495 u85 85),(R u57 (R u27 Z3015 27) 57),Z4380⟩,⟨⟨Z733,(R Z7085 u98 98),Z733,Z733⟩,Z1659,Z3326,(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7452 u98 98) u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 (R u100 Z2263 100) 108),Z3574,Z6030⟩⟩,⟨⟨⟨Z149,(R (R Z6509 u46 46) u110 110),Z149,Z149⟩,Z1347,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u108 Z607 108),(R (R (R Z6869 u46 46) u68 68) u110 110),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1537,(R u57 Z3118 57),Z4548⟩,⟨⟨Z778,(R (R Z7158 u46 46) u110 110),Z778,Z778⟩,(R u101 Z1894 101),Z3378,(R Z5369 u56 56)⟩,⟨⟨Z1135,(R (R (R Z7525 u46 46) u98 98) u110 110),Z1135,Z1135⟩,Z2382,Z3645,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R (R Z6606 u46 46) u104 104) u110 110),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u91 Z1387 91),(R (R u55 (R Z2830 u53 53) 55) u56 56),Z4072⟩,⟨⟨Z668,(R (R Z6940 u46 46) u110 110),Z668,Z668⟩,(R u27 Z1564 27),Z3202,Z4724⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7257 u99 99) u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u55 (R u37 Z1972 37) 55),Z3441,(R Z5508 u22 22)⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R (R Z7644 u98 98) u104 104),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,Z2434,Z3716,Z6126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6310 u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1228,(R (R (R Z7754 u46 46) u98 98) u110 110),Z1228,Z1228⟩,(R Z2565 u52 52),Z3824⟩,⟨⟨(R u65 Z437 65),(R Z6719 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1426 91),(R u121 Z2973 121),(R Z4316 u22 22)⟩,⟨⟨Z708,(R (R Z7022 u46 46) u110 110),Z708,Z708⟩,Z1626,Z3271,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z7372 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2197 108),Z3519,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6379 u46 46) u110 110),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u116 (R u100 Z2685 100) 116),Z3870⟩,⟨⟨(R u27 Z528 27),(R (R Z6805 u68 68) u128 128),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1504,(R u121 (R u91 Z3041 91) 121),Z4420⟩,⟨⟨Z753,(R Z7110 u104 104),Z753,Z753⟩,(R u101 (R u65 Z1704 65) 101),Z3339,(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨⟨Z1026,(R (R (R Z7462 u46 46) u104 104) u110 110),Z1026,Z1026⟩,(R u108 Z2268 108),Z3602,Z6040⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6538 u98 98) u104 104),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1356,Z2790,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z6895 u46 46) u110 110),Z621,Z621⟩,Z1541,(R u121 Z3136 121),Z4616⟩,⟨⟨Z790,(R Z7180 u104 104),Z790,Z790⟩,(R u101 Z1899 101),Z3385,(R Z5414 u56 56)⟩,⟨⟨Z1139,(R (R Z7538 u99 99) u128 128),Z1139,Z1139⟩,Z2392,Z3666,(R Z6070 u104 104)⟩⟩,⟨⟨⟨Z298,(R Z6612 u104 104),Z298,Z298⟩,(R u91 Z1391 91),(R u57 Z2929 57),Z4120⟩,⟨⟨Z672,(R (R Z6953 u46 46) u110 110),Z672,Z672⟩,(R u27 Z1571 27),(R (R Z3208 u110 110) u128 128),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z7271 u104 104) u128 128),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3447,(R Z5747 u56 56)⟩,⟨⟨(R u55 Z1167 55),(R (R (R Z7661 u46 46) u104 104) u110 110),(R u55 Z1167 55),(R u55 Z1167 55)⟩,Z2445,Z3756,Z6158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6198 u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z7691 u46 46) u98 98) u110 110),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R (R (R Z2485 u104 104) u110 110) u128 128),Z3776⟩,⟨⟨(R Z326 u5 5),(R (R Z6654 u46 46) u110 110),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u27 Z1399 27),(R u121 Z2941 121),(R Z4240 u56 56)⟩,⟨⟨Z679,(R (R Z6976 u46 46) u110 110),Z679,Z679⟩,(R u91 Z1586 91),(R u55 Z3225 55),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z906 u22 22),(R Z7310 u98 98),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u57 Z2067 57),Z3488,(R Z5871 u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6327 u46 46) u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1242,(R (R Z7771 u99 99) u104 104),Z1242,Z1242⟩,(R u116 Z2582 116),Z3839⟩,⟨⟨Z472,(R (R (R Z6742 u46 46) u68 68) u110 110),Z472,Z472⟩,(R u21 Z1449 21),(R u121 Z2979 121),(R Z4344 u22 22)⟩,⟨⟨(R Z720 u110 110),(R Z7045 u104 104),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1649,Z3283,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z7403 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 (R u100 Z2254 100) 108),Z3545,(R (R Z5997 u68 68) u104 104)⟩⟩,⟨⟨⟨Z88,(R Z6458 u99 99),Z88,Z88⟩,Z1319,(R u116 Z2691 116),Z3891⟩,⟨⟨Z579,(R (R (R (R Z6842 u46 46) u68 68) u98 98) u110 110),Z579,Z579⟩,Z1519,(R u116 (R u108 Z3092 108) 116),Z4464⟩,⟨⟨Z761,(R (R (R Z7131 u46 46) u98 98) u110 110),Z761,Z761⟩,(R Z1788 u36 36),Z3355,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7487 u128 128),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u37 Z2291 37),Z3632,Z6048⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6571 u99 99) u104 104),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1379 91),Z2802,(R (R (R Z4036 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z640 u5 5),Z6920,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1546,Z3155,Z4672⟩,⟨⟨Z819,Z7210,Z819,Z819⟩,(R u37 Z1959 37),Z3413,(R Z5462 u22 22)⟩,⟨⟨Z1148,(R (R Z7552 u46 46) u110 110),Z1148,Z1148⟩,Z2406,Z3691,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6210 u46 46) u110 110),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1201,(R (R Z7720 u46 46) u110 110),Z1201,Z1201⟩,Z2547,Z3810⟩,⟨⟨(R Z350 u72 72),(R (R Z6663 u46 46) u110 110),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u27 Z1403 27),(R u57 Z2949 57),Z4272⟩,⟨⟨Z688,(R (R (R Z6995 u46 46) u98 98) u110 110),Z688,Z688⟩,(R u91 Z1596 91),(R (R Z3259 u119 119) u128 128),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z930,(R Z7333 u98 98),Z930,Z930⟩,Z2137,Z3495,(R Z5955 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6364 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1251 u72 72),(R (R (R (R Z7786 u46 46) u99 99) u110 110) u128 128),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u55 Z2606 55),Z3858⟩,⟨⟨Z497,(R (R Z6785 u68 68) u104 104),Z497,Z497⟩,Z1476,(R u57 (R u27 Z3003 27) 57),(R Z4360 u22 22)⟩,⟨⟨Z724,(R (R Z7076 u46 46) u110 110),Z724,Z724⟩,(R Z1656 u128 128),Z3321,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7428 u46 46) u110 110),Z1001,Z1001⟩,(R u108 Z2259 108),Z3551,(R (R (R Z6007 u46 46) u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6494 u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1330,(R u101 Z2732 101),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u108 Z598 108),(R (R (R (R Z6850 u46 46) u68 68) u99 99) u110 110),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1533,(R u57 Z3111 57),Z4536⟩,⟨⟨Z770,(R (R (R Z7146 u46 46) u104 104) u110 110),Z770,Z770⟩,(R u101 Z1891 101),Z3373,(R Z5326 u22 22)⟩,⟨⟨Z1132,(R (R Z7516 u46 46) u110 110),Z1132,Z1132⟩,(R u101 Z2316 101),Z3641,Z6056⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R Z6580 u46 46) u99 99) u110 110),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1383 91),(R u55 Z2824 55),Z4052⟩,⟨⟨Z647,Z6932,Z647,Z647⟩,Z1552,Z3173,(R Z4712 u56 56)⟩,⟨⟨(R Z827 u72 72),(R Z7238 u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1969 37),Z3432,(R (R Z5505 u22 22) u56 56)⟩,⟨⟨(R u55 Z1157 55),(R Z7633 u98 98),(R u55 Z1157 55),(R u55 Z1157 55)⟩,Z2431,Z3707,(R Z6100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6271 u46 46) u110 110),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R (R Z7742 u46 46) u98 98) u104 104) u110 110),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,Z2561,Z3818⟩,⟨⟨(R u1 Z411 1),(R Z6708 u128 128),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1423 91),(R u57 Z2954 57),Z4304⟩,⟨⟨Z702,(R (R Z7008 u99 99) u128 128),Z702,Z702⟩,Z1620,Z3267,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨Z934,(R (R Z7362 u99 99) u104 104),Z934,Z934⟩,Z2181,Z3512,(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6371 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7816 u104 104) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u116 (R u100 Z2679 100) 116),Z3862⟩,⟨⟨Z510,(R (R Z6796 u68 68) u98 98),Z510,Z510⟩,(R Z1499 u85 85),(R u121 (R u91 Z3029 91) 121),(R Z4408 u56 56)⟩,⟨⟨Z739,(R Z7087 u104 104),Z739,Z739⟩,(R u37 (R u1 Z1666 1) 37),Z3327,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z1013 u52 52),(R (R Z7453 u99 99) u104 104),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2265 108),Z3579,Z6034⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6510 u46 46) u110 110),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1350,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u108 Z610 108),(R (R (R Z6871 u46 46) u68 68) u110 110),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1538,(R u57 Z3124 57),Z4552⟩,⟨⟨Z783,(R (R Z7160 u46 46) u110 110),Z783,Z783⟩,(R u101 Z1895 101),Z3380,(R Z5399 u56 56)⟩,⟨⟨Z1136,(R Z7526 u98 98),Z1136,Z1136⟩,Z2383,Z3661,(R Z6064 u98 98)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R (R Z6607 u46 46) u104 104) u110 110),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u91 Z1388 91),(R u55 (R Z2832 u53 53) 55),(R Z4108 u56 56)⟩,⟨⟨Z669,(R Z6945 u128 128),Z669,Z669⟩,(R u27 Z1565 27),(R (R Z3205 u110 110) u128 128),Z4728⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z7259 u46 46) u99 99) u110 110),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1973 37),Z3443,(R Z5538 u56 56)⟩,⟨⟨(R u21 Z1162 21),(R (R (R Z7646 u46 46) u98 98) u110 110),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2435,Z3718,(R Z6130 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6317 u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1229,(R (R (R Z7756 u46 46) u98 98) u110 110),Z1229,Z1229⟩,(R u116 Z2568 116),Z3825⟩,⟨⟨(R u65 Z443 65),(R (R Z6721 u68 68) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1427 91),(R u121 Z2974 121),(R Z4320 u22 22)⟩,⟨⟨Z709,(R (R Z7024 u46 46) u110 110),Z709,Z709⟩,Z1629,Z3274,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R Z7374 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2203 108),Z3521,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6398 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 (R u91 Z1293 91) 121),(R u116 Z2686 116),Z3873⟩,⟨⟨(R u91 Z557 91),(R (R (R Z6823 u46 46) u68 68) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1507,Z3052,Z4428⟩,⟨⟨Z754,(R (R Z7112 u46 46) u110 110),Z754,Z754⟩,(R (R Z1734 u36 36) u38 38),Z3341,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u116 Z1028 116),(R (R Z7467 u104 104) u128 128),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u108 (R u100 Z2269 100) 108),Z3603,Z6041⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z6545 u46 46) u98 98) u110 110),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1357,Z2794,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z624,(R Z6900 u128 128),Z624,Z624⟩,Z1542,(R u121 Z3137 121),Z4620⟩,⟨⟨(R Z798 u8 8),(R (R Z7182 u46 46) u110 110),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u101 Z1901 101),Z3388,(R Z5436 u22 22)⟩,⟨⟨Z1140,(R (R (R Z7540 u46 46) u104 104) u110 110),Z1140,Z1140⟩,Z2394,Z3668,(R (R Z6077 u46 46) u110 110)⟩⟩,⟨⟨⟨Z300,(R Z6618 u104 104),Z300,Z300⟩,(R u91 Z1393 91),(R u121 Z2930 121),Z4136⟩,⟨⟨Z673,(R Z6958 u128 128),Z673,Z673⟩,(R u27 Z1572 27),(R Z3209 u110 110),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7278 u46 46) u110 110),Z883,Z883⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3449,(R Z5748 u56 56)⟩,⟨⟨Z1180,(R Z7662 u104 104),Z1180,Z1180⟩,Z2455,Z3758,Z6170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17720 ok17720)
