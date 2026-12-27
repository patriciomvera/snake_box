import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24319 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7822122132363240767512) (lf 155655) (lf 155655)) (node (lf 130304007577765) (lf 8560081961807954444302) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832853147) (lf 130855172161606) (lf 14832853147) (lf 14832853147)) (lf 9445872510601273245884)) (node (node (lf 679955) (lf 125356808634426) (lf 679955) (lf 679955)) (node (lf 3825639465) (lf 8781532969282489057306) (lf 3825639465) (lf 3825639465)) (lf 123709958095056) (lf 3244315)) (node (node (lf 4093878285) (lf 8781496930589865377800) (lf 4093878285) (lf 4093878285)) (node (lf 4228341791) (lf 103365904662576) (lf 4228341791) (lf 4228341791)) (lf 66527500754985) (lf 3244381)) (node (node (lf 6641602578041397330052) (lf 129751768203276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 181426532859982) (lf 8707746005082144538672) (lf 181426532859982) (lf 181426532859982)) (lf 8389566549) (lf 102265050841116))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567662002214) (lf 114358739402766) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12839492374438441811996) (lf 122060555403356) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841345)) (node (node (lf 5838725143) (lf 6493884492663606050824) (lf 5838725143) (lf 5838725143)) (node (lf 1414197357364871227) (lf 8781713113267584204826) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 59930162520101) (lf 3211569)) (node (node (lf 2080563215) (lf 120955406614536) (lf 2080563215) (lf 2080563215)) (node (lf 70922862567473) (lf 108864805060676) (lf 70922862567473) (lf 70922862567473)) (lf 7449960547) (lf 3309929)) (node (node (lf 15503581351) (lf 8117459182130410602508) (lf 15503581351) (lf 15503581351)) (node (lf 22549241934) (lf 8707863098672456384560) (lf 22549241934) (lf 22549241934)) (lf 1693419988130267192) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 8412553054010376405022) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 90170288537626) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034719) (lf 8707863122861712195676) (lf 53332690034719) (lf 53332690034719)) (lf 1157564759124213952)) (node (node (lf 12349284488) (lf 8191047997842755108872) (lf 12349284488) (lf 12349284488)) (node (lf 35738221977645) (lf 8117360116132747804708) (lf 35738221977645) (lf 35738221977645)) (lf 134705812644037) (lf 3522881)) (node (node (lf 6509813785) (lf 9445777875628221857800) (lf 6509813785) (lf 6509813785)) (node (lf 21743960133) (lf 120960238452816) (lf 21743960133) (lf 21743960133)) (lf 139104127639781) (lf 3424627)) (node (node (lf 128104447402149) (lf 6493947546356924235790) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241820755) (lf 130854501072956) (lf 6241820755) (lf 6241820755)) (lf 17114833147) (lf 116560312827956))) (node (node (node (lf 10470137988) (lf 126455112319016) (lf 10470137988) (lf 10470137988)) (node (lf 11363716799950966136868) (lf 129752707727386) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1843297) (lf 3260685)) (node (node (lf 1286173) (lf 120955406614536) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 8191246171619522560036) (lf 139101174472885) (lf 139101174472885)) (lf 13208364209916567371814) (lf 3342667)) (node (node (lf 55528088969251) (lf 6493992581253686394892) (lf 55528088969251) (lf 55528088969251)) (node (lf 15638077639) (lf 140752253354076) (lf 15638077639) (lf 15638077639)) (lf 140203773452463) (lf 3441023)) (node (node (lf 8560081976655523119240) (lf 8707601871202370748430) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609976631495) (lf 8191345268403510935620) (lf 122609976631495) (lf 122609976631495)) (lf 68726792364093) (lf 123159530176596)))) (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 8560136005003482988558) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569883) (lf 9445723866517553774662) (lf 14698569883) (lf 14698569883)) (lf 14093889002893577273406)) (node (node (lf 115459056910483) (lf 138551351017536) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120639529) (lf 8781587012478017601562) (lf 8120639529) (lf 8120639529)) (lf 140752589652176) (lf 3211553)) (node (node (lf 103914386186381) (lf 8117450172732132589576) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 1441840) (lf 12953575599) (lf 12953575599)) (lf 15638257893) (lf 3162463)) (node (node (lf 8412526040113757855876) (lf 96766418878476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376005711) (lf 8191246178216592326704) (lf 6376005711) (lf 6376005711)) (lf 16980582645) (lf 1277980))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155279) (lf 120955809267726) (lf 105015240155279) (lf 105015240155279)) (node (lf 139103053766869) (lf 140752253354076) (lf 139103053766869) (lf 139103053766869)) (lf 70926889590849)) (node (node (lf 10671546515) (lf 7231763262812585050120) (lf 10671546515) (lf 10671546515)) (node (lf 137451571470490) (lf 108862657576996) (lf 137451571470490) (lf 137451571470490)) (lf 57731139018789) (lf 3391797)) (node (node (lf 87421577519247) (lf 130851011411976) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268288241712) (lf 122058944790596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906726115) (lf 3244397)) (node (node (lf 26940786663433) (lf 120955675049996) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 7305793462074738245692) (lf 5839167571) (lf 5839167571)) (lf 140754200461544) (lf 136350717116456))) (node (node (node (lf 145138219294726) (lf 9298185920734395400222) (lf 145138219294726) (lf 145138219294726)) (node (lf 1369129474381430824) (lf 7674584209669826576410) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 105785658228184424664121374) (lf 8781713149551467921500) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 10404369013426366930962) (lf 6493992579054663139336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 103365099356196) (lf 68723839311901) (lf 68723839311901)) (lf 134706081079461) (lf 3227973)) (node (node (lf 6510092313) (lf 7305550241306580729868) (lf 6510092313) (lf 6510092313)) (node (lf 14295801989) (lf 130855843250256) (lf 14295801989) (lf 14295801989)) (lf 138554371817700) (lf 3252619)) (node (node (lf 101716705222821) (lf 84671925010446) (lf 101716705222821) (lf 101716705222821)) (node (lf 7852499029) (lf 9445723861019995635772) (lf 7852499029) (lf 7852499029)) (lf 17114816747) (lf 105565599039546))) (node (node (node (lf 1171471) (lf 9297969755648862617644) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 7305703371390492999706) (lf 134153036562613) (lf 134153036562613)) (lf 70925010329681) (lf 3211535)) (node (node (lf 6241361947) (lf 130851011411976) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971885) (lf 8191291207615796346916) (lf 139100905971885) (lf 139100905971885)) (lf 131407277777063) (lf 3260753)) (node (node (lf 55528894341157) (lf 90169349013516) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 129757942218856) (lf 14027366537) (lf 14027366537)) (lf 139654017630382) (lf 92369177608216)) (node (node (lf 33538393350181) (lf 107761669537806) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211594469526) (lf 8560289157077627813956) (lf 118211594469526) (lf 118211594469526)) (lf 139105067180221) (lf 1835104)))) (node (node (node (node (lf 1335431) (lf 7822284261949826400280) (lf 1335431) (lf 1335431)) (node (lf 846773498580074636) (lf 8117450176030667472910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 68725718605909) (lf 122059750096976) (lf 68725718605909) (lf 68725718605909)) (lf 1153061709118554334)) (node (node (lf 5704687645) (lf 9372081019704308629600) (lf 5704687645) (lf 5704687645)) (node (lf 16711622837) (lf 129752707727386) (lf 16711622837) (lf 16711622837)) (lf 15772459235) (lf 3227941)) (node (node (lf 103364630364300) (lf 8781532959386884407304) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325087) (lf 130853695766576) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3375461)) (node (node (lf 6912598055) (lf 8560136003903971360780) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 122057602613296) (lf 7449731143) (lf 7449731143)) (lf 16980549861) (lf 105563719991326))) (node (node (node (lf 2617368583) (lf 9297969746852769595420) (lf 2617368583) (lf 2617368583)) (node (lf 855780697969049742) (lf 130851414065166) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103322218653) (lf 140752387571806) (lf 139103322218653) (lf 139103322218653)) (lf 141304359002337)) (node (node (lf 1253401) (lf 8707502788712033533960) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 122056797306916) (lf 35738222026797) (lf 35738222026797)) (lf 107598678076773038304280612) (lf 3522871)) (node (node (lf 122608365592719) (lf 8707854069482969071624) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 140750642741316) (lf 141300197695665) (lf 141300197695665)) (lf 1126030764565946594) (lf 3162479)) (node (node (lf 57728185999397) (lf 130851279847436) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698586323) (lf 108864268189756) (lf 14698586323) (lf 14698586323)) (lf 8523849851) (lf 1409068))) (node (node (node (lf 11342651529) (lf 98967321215016) (lf 11342651529) (lf 11342651529)) (node (lf 864788446912544936) (lf 8781388854094412939290) (lf 864788446912544936) (lf 864788446912544936)) (lf 140202833862815) (lf 3178761)) (node (node (lf 102815008776339) (lf 8117306057544056471560) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570745373) (lf 107763145932836) (lf 68723570745373) (lf 68723570745373)) (lf 8707908163813707907236) (lf 3162439)) (node (node (lf 1297089473536049180) (lf 6051225687487578062860) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1468220762757849094) (lf 1900648) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 138554371768492) (lf 3473785)) (node (node (lf 128105521160357) (lf 6936714440123032567822) (lf 128105521160357) (lf 128105521160357)) (node (lf 134705007206597) (lf 8117459212916736180292) (lf 134705007206597) (lf 134705007206597)) (lf 16846119099) (lf 116561118134336))) (node (node (node (lf 96217938911367) (lf 139649520484396) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564857) (lf 7231970438291049119770) (lf 1564857) (lf 1564857)) (lf 6510321745) (lf 3326223)) (node (node (lf 51129237069837) (lf 8191147077034557440008) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697964) (lf 127554355527716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1071984270166999238) (lf 3359063)) (node (node (lf 10773348927599370608674) (lf 96766418878476) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 114362498449544) (lf 140753327095916) (lf 114362498449544) (lf 114362498449544)) (lf 2007267) (lf 105563317338136)) (node (node (lf 59927477755949) (lf 120955809267726) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241869907) (lf 8781713136357328388164) (lf 6241869907) (lf 6241869907)) (lf 141304224653501) (lf 126459138850916)))) (node (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8781532962685419290638) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861204) (lf 140751448047696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1148555359906676926)) (node (node (lf 1243039680132513810) (lf 136354877866086) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 16711622825) (lf 8560289133987883630618) (lf 16711622825) (lf 16711622825)) (lf 15772442787) (lf 3457321)) (node (node (lf 120958896808076) (lf 8560181037701221892104) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325151) (lf 120958896275516) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3408231)) (node (node (lf 15503532199) (lf 8191237151226128269324) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 140749300564016) (lf 7449731087) (lf 7449731087)) (lf 16443547829) (lf 95668786282536))) (node (node (node (lf 10134610055) (lf 9298023790048298139676) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 8560289127390813863950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520860) (lf 130857722298476) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224555201)) (node (node (lf 3825410057) (lf 7231817306008113594376) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860085) (lf 7231916400593078714404) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681061) (lf 3195197)) (node (node (lf 999903581552459918) (lf 8781650052977196253192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231119024) (lf 127556637229126) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1639370194860933164) (lf 3342703)) (node (node (lf 89464347826477860678582308) (lf 9445777877827245113356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14698569875) (lf 120958896275516) (lf 14698569875) (lf 14698569875)) (lf 8523833451) (lf 98967723868206))) (node (node (node (lf 17985536013) (lf 116559507521576) (lf 17985536013) (lf 17985536013)) (node (lf 105564995944616) (lf 108861986488346) (lf 105564995944616) (lf 105564995944616)) (lf 1144037465621479638) (lf 3326217)) (node (node (lf 981871590655615122) (lf 107761266884616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187741) (lf 8781532974780047196196) (lf 106115557187741) (lf 106115557187741)) (lf 1892455) (lf 3162443)) (node (node (lf 15235063971) (lf 84671790792716) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121478) (lf 122060555403356) (lf 126458200121478) (lf 126458200121478)) (lf 13503516619794991923246) (lf 3375485)) (node (node (lf 128104984289417) (lf 90169483231246) (lf 128104984289417) (lf 128104984289417)) (node (lf 134154714497220) (lf 127556503011396) (lf 134154714497220) (lf 134154714497220)) (lf 70926889492573) (lf 1572928))) (node (node (node (lf 11678236815) (lf 9298023803242437673012) (lf 11678236815) (lf 11678236815)) (node (lf 1564823) (lf 107762474844186) (lf 1564823) (lf 1564823)) (lf 141302345490653) (lf 3277077)) (node (node (lf 761885) (lf 7231970428395444469768) (lf 761885) (lf 761885)) (node (lf 9298023808193998979228) (lf 8191345250811324891172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1071983720075411622) (lf 3539287)) (node (node (lf 125906229436579) (lf 114358605185036) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309071496) (lf 107763951239216) (lf 127557309071496) (lf 127557309071496)) (lf 1859795) (lf 138548666662936)) (node (node (lf 59926403915789) (lf 7231916388498450808846) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961242) (lf 120959567364166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131196) (lf 2064508))))) (node (node (node (node (node (lf 286727) (lf 85772107743256) (lf 286727) (lf 286727)) (node (lf 103915728511117) (lf 8707655914397899292686) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967070931) (lf 140750776959046) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 1812127763) (lf 9298167925027583557696) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 108861986488346) (lf 8120639541) (lf 8120639541)) (lf 140752589668572) (lf 3277083)) (node (node (lf 6241361933) (lf 7305793433487435923464) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 107763951239216) (lf 8523341883) (lf 8523341883)) (lf 66527500738601) (lf 3277149)) (node (node (lf 8412526040113757855906) (lf 130851279847436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 8781532981377116962864) (lf 1925339) (lf 1925339)) (lf 8389566517) (lf 105563585773596))) (node (node (node (lf 882795696314450053) (lf 139648178307096) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 91277957943850287122137102) (lf 8117504219226196017166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709890978005) (lf 127558113624156) (lf 123709890978005) (lf 123709890978005)) (lf 70927023808609)) (node (node (lf 10268893331) (lf 76974940848136) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751533025091610) (lf 96768029491236) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 55531981545509) (lf 3309873)) (node (node (lf 4228112399) (lf 122054918258696) (lf 4228112399) (lf 4228112399)) (node (lf 8657575997) (lf 114362363281476) (lf 8657575997) (lf 8657575997)) (lf 8255299691) (lf 3441003)) (node (node (lf 8486285992611741450374) (lf 8191246158425383026700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 8781650074967428808752) (lf 184724396580942) (lf 184724396580942)) (lf 141303956283577) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 8265006123018195828766) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681343016) (lf 6936714446720102334490) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332690001951) (lf 9445732885811436437596) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855778496)) (node (node (lf 1269787) (lf 8559982879317617229832) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 8191147092427720228900) (lf 35738221977629) (lf 35738221977629)) (lf 134705812644005) (lf 3547567)) (node (node (lf 6510092319) (lf 8781713103371979554824) (lf 6510092319) (lf 6510092319)) (node (lf 21744091205) (lf 122059750096976) (lf 21744091205) (lf 21744091205)) (lf 130307900350637) (lf 3473779)) (node (node (lf 97318121824393) (lf 6936669404126758780942) (lf 97318121824393) (lf 97318121824393)) (node (lf 5704933445) (lf 140750105870396) (lf 5704933445) (lf 5704933445)) (lf 16980599019) (lf 123157382692916))) (node (node (node (lf 11543879812) (lf 136350717116456) (lf 11543879812) (lf 11543879812)) (node (lf 103916265447589) (lf 130852219371546) (lf 103916265447589) (lf 103916265447589)) (lf 53332690051153) (lf 3293453)) (node (node (lf 237595) (lf 122054918258696) (lf 237595) (lf 237595)) (node (lf 106115557073053) (lf 9445624768634053771300) (lf 106115557073053) (lf 106115557073053)) (lf 13208337187768711561254) (lf 3178833)) (node (node (lf 55528894275619) (lf 6936714439023520940044) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027382921) (lf 127558247841886) (lf 14027382921) (lf 14027382921)) (lf 139654017663206) (lf 3539327)) (node (node (lf 8560118005452542083208) (lf 9445471634152094990350) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 118211661586583) (lf 8560280149878373056580) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772) (lf 1736788)))) (node (node (node (node (lf 1204357) (lf 7822203197156533583896) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 7305793436785970806798) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846119067) (lf 8781650087062056714310) (lf 16846119067) (lf 16846119067)) (lf 141304358985967)) (node (node (lf 5704458259) (lf 139650862661696) (lf 5704458259) (lf 5704458259)) (node (lf 12953526453) (lf 120956614574106) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 3277089)) (node (node (lf 121506572230797) (lf 8191237149027105013768) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 120958090969136) (lf 12953575583) (lf 12953575583)) (lf 128108608659625) (lf 3211615)) (node (node (lf 2751782947) (lf 8560081960708442816524) (lf 2751782947) (lf 2751782947)) (node (lf 7449747535) (lf 114361021104176) (lf 7449747535) (lf 7449747535)) (lf 16712114405) (lf 136349911810076))) (node (node (node (lf 2617319431) (lf 6862999529118679597084) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 122055320911886) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510733455517) (lf 127558247841886) (lf 121510733455517) (lf 121510733455517)) (lf 70926889394241)) (node (node (lf 14429642899) (lf 78074452492296) (lf 14429642899) (lf 14429642899)) (node (lf 137451705688218) (lf 114360215797796) (lf 137451705688218) (lf 137451705688218)) (lf 64328745918533) (lf 3359031)) (node (node (lf 105014032031887) (lf 140746616209416) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 127556503011396) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3260781)) (node (node (lf 26940786647049) (lf 122055186694156) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 107764756545596) (lf 6107603027) (lf 6107603027)) (lf 140754200461496) (lf 138549740404776))) (node (node (node (lf 1188972293469052934) (lf 8264916056523206393896) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369129474381414440) (lf 90170288537626) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 140202833862875) (lf 8781713156148537688168) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 87421711769747) (lf 6936714436824497684488) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661785629) (lf 8781496945983028166692) (lf 33538661785629) (lf 33538661785629)) (lf 130307497435301) (lf 3260741)) (node (node (lf 1297071879068287000) (lf 78074720927756) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 125358554259588) (lf 140751448047696) (lf 125358554259588) (lf 125358554259588)) (lf 130307833233580) (lf 3375481)) (node (node (lf 97318121808009) (lf 8559982882616152113166) (lf 97318121808009) (lf 97318121808009)) (node (lf 7852433477) (lf 8707908141265799938108) (lf 7852433477) (lf 7852433477)) (lf 17114816731) (lf 123157785346106))) (node (node (node (lf 1216014782356905990) (lf 7084387488397454164012) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134152768102564) (lf 96767358402586) (lf 134152768102564) (lf 134152768102564)) (lf 6510338129) (lf 3244303)) (node (node (lf 1946378253) (lf 7231916385199915925512) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971869) (lf 9445669804630327558180) (lf 139100905971869) (lf 139100905971869)) (lf 128108608413863) (lf 3293521)) (node (node (lf 10773132750418941878306) (lf 8117306059743079727116) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15637979273) (lf 130857453863016) (lf 15637979273) (lf 15637979273)) (lf 811091) (lf 94568200896536)) (node (node (lf 26941055082509) (lf 108861181181966) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060220711062) (lf 8781650085962545086532) (lf 122060220711062) (lf 122060220711062)) (lf 141304224719085) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 8191237152325639897102) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51133398294557) (lf 127557308317776) (lf 51133398294557) (lf 51133398294557)) (lf 1153061709118554302)) (node (node (lf 1243022086335823890) (lf 126459138850916) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 12953526441) (lf 130852219371546) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 3309861)) (node (node (lf 120956816408716) (lf 108860778528776) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325179) (lf 107764756545596) (lf 17114325179) (lf 17114325179)) (lf 15638241449) (lf 3391845)) (node (node (lf 11342766243) (lf 7305793435686459179020) (lf 11342766243) (lf 11342766243)) (node (lf 5302181903) (lf 127555160834096) (lf 5302181903) (lf 5302181903)) (lf 16980549845) (lf 123155906297886))) (node (node (node (lf 4764852231) (lf 7084387479601361141788) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410598) (lf 140747018862606) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103053717661) (lf 129757942218856) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002305)) (node (node (lf 1677910025) (lf 6051225685288554807304) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311931) (lf 127554355527716) (lf 68723839311931) (lf 68723839311931)) (lf 130307766132963) (lf 3359035)) (node (node (lf 855771350710796430) (lf 8781641045777941495816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 1622086) (lf 869299194305118384) (lf 869299194305118384)) (lf 1941613) (lf 3211631)) (node (node (lf 57727112224777) (lf 140746884644876) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 8117459208518689669180) (lf 14295916691) (lf 14295916691)) (lf 8389615723) (lf 136350985551916))) (node (node (node (lf 756688309476966532) (lf 7084387486198430908456) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318457409704) (lf 96767358402586) (lf 97318457409704) (lf 97318457409704)) (lf 140202699612375) (lf 3211529)) (node (node (lf 120407194820755) (lf 8781388844198808289288) (lf 120407194820755) (lf 120407194820755)) (node (lf 95509714830349899919622172) (lf 8117450188125295378468) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9003056068993060733092) (lf 3211591)) (node (node (lf 1297089473536049176) (lf 84671790792716) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1468229558850871302) (lf 1933420) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1957999) (lf 3539321)) (node (node (lf 128104447385737) (lf 7231862345302922264590) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269653364932) (lf 8191291225207982391364) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072701) (lf 123158187999296))) (node (node (node (lf 95668115988614) (lf 7084387492795500675124) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515687) (lf 103364428267546) (lf 1515687) (lf 1515687)) (lf 8657838173) (lf 3178773)) (node (node (lf 51131384569883) (lf 8560081958509419560968) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697948) (lf 129753378816036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1071984270166999206) (lf 3408215)) (node (node (lf 10773348927599370633253) (lf 103363488743436) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1044949476048404616) (lf 7231970450385677025328) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2007251) (lf 116558433779736)) (node (node (lf 59926672416781) (lf 122055320911886) (lf 59926672416781) (lf 59926672416781)) (node (lf 8255152219) (lf 114362497499206) (lf 8255152219) (lf 8255152219)) (lf 139104664527069) (lf 1867876)))) (node (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 108861181181966) (lf 61027123601455) (lf 61027123601455)) (node (lf 12839366271999406669852) (lf 8191345275000580702288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105473)) (node (node (lf 1243039680132513816) (lf 138555109113976) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 16711622809) (lf 8707908122574102265882) (lf 16711622809) (lf 16711622809)) (lf 1053968771944571042) (lf 3440943)) (node (node (lf 1302559) (lf 114358336749576) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 127555966140476) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3424615)) (node (node (lf 11745419427) (lf 8560172032700990390284) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 8560280138883256778800) (lf 1712209) (lf 1712209)) (lf 16443416757) (lf 98967321215016))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 8707908115977032499214) (lf 1450033) (lf 1450033)) (node (lf 1135028616763703452) (lf 140753327095916) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141303956119745)) (node (node (lf 10268885128) (lf 7305604282303086018568) (lf 10268885128) (lf 10268885128)) (node (lf 33539064438813) (lf 7305703376888051138596) (lf 33539064438813) (lf 33539064438813)) (lf 134706081112293) (lf 3277117)) (node (node (lf 2080612377) (lf 9445732839631948070920) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620096901296) (lf 130855172161606) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1639378441399517228) (lf 3482023)) (node (node (lf 89464347826477860678582280) (lf 9445804899425009385484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981902380739747986) (lf 122058407919676) (lf 981902380739747986) (lf 981902380739747986)) (lf 8523833435) (lf 116559910174766))) (node (node (node (lf 147337511141389) (lf 8412724196293774934056) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 114359544709146) (lf 1482805) (lf 1482805)) (lf 1008928926708973726) (lf 3178765)) (node (node (lf 981886983952629915) (lf 108860778528776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 9445615761434799013924) (lf 103916399599773) (lf 103916399599773)) (lf 57731273482311) (lf 3195211)) (node (node (lf 15235080355) (lf 8117261023746805940236) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 127558113624156) (lf 14027382981) (lf 14027382981)) (lf 13503584176538449985582) (lf 3416479)) (node (node (lf 128105521160329) (lf 8117306060842591354894) (lf 128105521160329) (lf 128105521160329)) (node (lf 134155184283844) (lf 129755526299716) (lf 134155184283844) (lf 134155184283844)) (lf 70926889492541) (lf 136352327729216))) (node (node (node (lf 95668115988614) (lf 125356405981236) (lf 95668115988614) (lf 95668115988614)) (node (lf 1368215) (lf 8191237158922709663770) (lf 1368215) (lf 1368215)) (lf 141302345490641) (lf 3326229)) (node (node (lf 4093878285) (lf 103363220307976) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 8707854084876131860516) (lf 4362592315) (lf 4362592315)) (lf 1908841) (lf 3490139)) (node (node (lf 95119098552453) (lf 1146892) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 8117450194722365145136) (lf 745551) (lf 745551)) (lf 137455329886418) (lf 92369446043676)) (node (node (lf 59927477723149) (lf 7305703364793423233038) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967087323) (lf 122059079008326) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345000124) (lf 2080894))))) (node (node (node (node (node (lf 286739) (lf 7822131139562495524888) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 7231970431693979353102) (lf 130304812916909) (lf 130304812916909)) (node (lf 16846151899) (lf 8191345269503022563398) (lf 16846151899) (lf 16846151899)) (lf 70927023726687)) (node (node (lf 14161207443) (lf 9371954901322555981888) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 8117504225823265783834) (lf 4362543145) (lf 4362543145)) (lf 1153045214564942032) (lf 3326235)) (node (node (lf 6241624093) (lf 7674728314962298044424) (lf 6241624093) (lf 6241624093)) (node (lf 4228243487) (lf 108863462883376) (lf 4228243487) (lf 4228243487)) (lf 1621353597059760168) (lf 3293533)) (node (node (lf 8412490009117514285188) (lf 7231916387398939181068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1917146) (lf 108863462883376) (lf 1917146) (lf 1917146)) (lf 7852564565) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 7084306414808068325404) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 8191291195521168441358) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103322218715) (lf 129757136912476) (lf 139103322218715) (lf 139103322218715)) (lf 70927023808577)) (node (node (lf 10671562903) (lf 8781280757807751200776) (lf 10671562903) (lf 10671562903)) (node (lf 104466222637210) (lf 103365099356196) (lf 104466222637210) (lf 104466222637210)) (lf 59930430971973) (lf 3326257)) (node (node (lf 6375596047) (lf 127552476479496) (lf 6375596047) (lf 6375596047)) (node (lf 4362543153) (lf 1605700) (lf 4362543153) (lf 4362543153)) (lf 13355992209000642732130) (lf 3178861)) (node (node (lf 1384489) (lf 8781541968785162420236) (lf 1384489) (lf 1384489)) (node (lf 22549364817) (lf 8707908134668730171440) (lf 22549364817) (lf 22549364817)) (lf 136905641238713) (lf 126455112319016))) (node (node (node (lf 1188972293469052934) (lf 8412580075608140677150) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369121227842879528) (lf 7231862351899992031258) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 69825364451359) (lf 8707908158857985982556) (lf 69825364451359) (lf 69825364451359)) (lf 1157563659344150720)) (node (node (lf 10404368998033204142098) (lf 8781343808202534502408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311925) (lf 8781442902787499622436) (lf 68723839311925) (lf 68723839311925)) (lf 128108474179749) (lf 3178821)) (node (node (lf 4362313753) (lf 78074720927756) (lf 4362313753) (lf 4362313753)) (node (lf 178127595274309) (lf 127557308317776) (lf 178127595274309) (lf 178127595274309)) (lf 139104127639725) (lf 3506547)) (node (node (lf 128104984289447) (lf 7231817309306648477710) (lf 128104984289447) (lf 128104984289447)) (node (lf 64327672045637) (lf 8560280145480326545468) (lf 64327672045637) (lf 64327672045637)) (lf 16980599003) (lf 1474612))) (node (node (node (lf 11544002701) (lf 6862999537914772619308) (lf 11544002701) (lf 11544002701)) (node (lf 103366442524836) (lf 140747824168986) (lf 103366442524836) (lf 103366442524836)) (lf 70925010329693) (lf 3326221)) (node (node (lf 1946378253) (lf 127552476479496) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472877) (lf 114360215797796) (lf 139101174472877) (lf 139101174472877)) (lf 131407277777123) (lf 3211601)) (node (node (lf 55528357437477) (lf 7231862344203410636812) (lf 55528357437477) (lf 55528357437477)) (node (lf 15637995657) (lf 129757271130206) (lf 15637995657) (lf 15637995657)) (lf 131407344877742) (lf 85772107743256)) (node (node (lf 8560118009301034107016) (lf 96766553096206) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609976533143) (lf 8707854102468317904964) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672658288700) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 7674728318260832927758) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029675162) (lf 8707908146763358076998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 5704491033) (lf 9298276029010826690656) (lf 5704491033) (lf 5704491033)) (node (lf 12416622761) (lf 122056126218266) (lf 12416622761) (lf 12416622761)) (lf 6778806307) (lf 3326241)) (node (node (lf 121508719730843) (lf 8560172030501967134728) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 122057602613296) (lf 17114341567) (lf 17114341567)) (lf 16712016103) (lf 3318163)) (node (node (lf 3154452519) (lf 7305757406889440149516) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 8560226095687728234544) (lf 5436465167) (lf 5436465167)) (lf 16712114389) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 7084360458003596869660) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 127552879132686) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218709) (lf 129757271130206) (lf 139103322218709) (lf 139103322218709)) (lf 70926620958785)) (node (node (lf 10671546503) (lf 8117206978352254140424) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 1343524) (lf 1548349) (lf 1548349)) (lf 64328745918501) (lf 3408183)) (node (node (lf 122606218076303) (lf 8191345235418162102280) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557171377) (lf 129755526299716) (lf 106115557171377) (lf 106115557171377)) (lf 16040943843) (lf 3309933)) (node (node (lf 57727649128485) (lf 127552744914956) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 8560172059089269456956) (lf 6107619411) (lf 6107619411)) (lf 136905574121656) (lf 139649252048936))) (node (node (node (lf 145138219417609) (lf 7084360464600666636328) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318524526761) (lf 8191093043734633545754) (lf 97318524526761) (lf 97318524526761)) (lf 123710025195679) (lf 3547567)) (node (node (lf 102815008792731) (lf 7231862342004387381256) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810925) (lf 7305793448880598712356) (lf 68723570810925) (lf 68723570810925)) (lf 9003074085041039229124) (lf 3293509)) (node (node (lf 1297089471254331416) (lf 8559928838321111941132) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630279) (lf 1802332) (lf 1630279) (lf 1630279)) (lf 138554371817644) (lf 3408249)) (node (node (lf 128104984289445) (lf 90169483231246) (lf 128104984289445) (lf 128104984289445)) (node (lf 12544308438262509879364) (lf 8781695117560772362300) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114816699) (lf 1523770))) (node (node (node (lf 1216014783430647814) (lf 9297996777246626889772) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 134153036538020) (lf 8117360110635189665818) (lf 134153036538020) (lf 134153036538020)) (lf 8657838175) (lf 3260687)) (node (node (lf 6241361947) (lf 96766150443016) (lf 6241361947) (lf 6241361947)) (node (lf 139100905906333) (lf 120957285662756) (lf 139100905906333) (lf 139100905906333)) (lf 131407143526599) (lf 3342673)) (node (node (lf 10773348923201055662114) (lf 8191093036038052151308) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15638077577) (lf 140753058660456) (lf 15638077577) (lf 15638077577)) (lf 1666398940121808978) (lf 95667712540696)) (node (node (lf 59926672416805) (lf 114358739402766) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 8707908145663846449220) (lf 1794139) (lf 1794139)) (lf 141304224719069) (lf 138553498501216)))) (node (node (node (node (lf 89070240841860) (lf 9298023787849274884120) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062946280693858444) (lf 8560172033800502018062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 68725987057749) (lf 129756331606096) (lf 68725987057749) (lf 68725987057749)) (lf 1153061709118423230)) (node (node (lf 1243039678521868306) (lf 136354743648356) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 12953526425) (lf 140747824168986) (lf 12953526425) (lf 12953526425)) (lf 15772475619) (lf 3375401)) (node (node (lf 120958896808090) (lf 8117459179931387346952) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819226783) (lf 108864268189756) (lf 12819226783) (lf 12819226783)) (lf 16712016041) (lf 3457381)) (node (node (lf 11745435815) (lf 107761535320076) (lf 11745435815) (lf 11745435815)) (node (lf 7449862223) (lf 129754184122416) (lf 7449862223) (lf 7449862223)) (lf 16980549813) (lf 1294366))) (node (node (node (lf 9597689991) (lf 9297996768450533867548) (lf 9597689991) (lf 9597689991)) (node (lf 1071953480082833550) (lf 8560280120191559106574) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1135030266232520916) (lf 130857453863016) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224751841)) (node (node (lf 204809) (lf 84671522357256) (lf 204809) (lf 204809)) (node (lf 33539064504365) (lf 129753378816036) (lf 33539064504365) (lf 33539064504365)) (lf 128108474425509) (lf 3440955)) (node (node (lf 999886538786652302) (lf 9445723832432693313544) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 120959567364166) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792478765) (lf 3285391)) (node (node (lf 31339370061833) (lf 8191345237617185357836) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698602707) (lf 8560181066288524214332) (lf 14698602707) (lf 14698602707)) (lf 8389615707) (lf 138550008840236))) (node (node (node (lf 1155085) (lf 8265006128515753967656) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 103364428267546) (lf 105564995961004) (lf 105564995961004)) (lf 122610245099679) (lf 3227913)) (node (node (lf 120409073901723) (lf 96766150443016) (lf 120409073901723) (lf 120409073901723)) (node (lf 95509714830349899516968988) (lf 8191237164420267802660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9003074083391570215076) (lf 3227975)) (node (node (lf 1297089473536032792) (lf 6936669403027247153164) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 15503909063) (lf 1949806) (lf 15503909063) (lf 15503909063)) (lf 69826438324327) (lf 3187075)) (node (node (lf 101716705222793) (lf 7305649321597894688782) (lf 101716705222793) (lf 101716705222793)) (node (lf 120960574963908) (lf 120959433146436) (lf 120960574963908) (lf 120960574963908)) (lf 68727732019293) (lf 125357211287616))) (node (node (node (lf 10604372102) (lf 102266661453876) (lf 10604372102) (lf 10604372102)) (node (lf 1515671) (lf 8117414153830718210074) (lf 1515671) (lf 1515671)) (lf 8657838161) (lf 3195157)) (node (node (lf 237581) (lf 8707655911099364409352) (lf 237581) (lf 237581)) (node (lf 9298023808194401632412) (lf 130852890460196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1044962122311188646) (lf 3424599)) (node (node (lf 95119098552483) (lf 107761535320076) (lf 95119098552483) (lf 95119098552483)) (node (lf 127556637982856) (lf 103365904662576) (lf 127556637982856) (lf 127556637982856)) (lf 2056419) (lf 125354526933016)) (node (node (lf 33538124849165) (lf 127552879132686) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241869851) (lf 8191291226307494019142) (lf 6241869851) (lf 6241869851)) (lf 139104664527037) (lf 1884262)))) (node (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 8117459183229922230286) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441861148) (lf 8560280156475442823248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401)) (node (node (lf 2080579607) (lf 139654620758136) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 8781695098869074690074) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1876069) (lf 3457327)) (node (node (lf 2080595983) (lf 8560226073697495678984) (lf 2080595983) (lf 2080595983)) (node (lf 4362592305) (lf 129754989428796) (lf 4362592305) (lf 4362592305)) (lf 7315742819) (lf 3457383)) (node (node (lf 15503515811) (lf 8781532961585907662860) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 8781641067768174051376) (lf 184724396580942) (lf 184724396580942)) (lf 13872528070710125199416) (lf 102265856147496))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 8781695092272004923406) (lf 26941189365801) (lf 26941189365801)) (node (lf 1135030266232471708) (lf 140753461313646) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1157564759124410592)) (node (node (lf 12349284502) (lf 7674539163777948139528) (lf 12349284502) (lf 12349284502)) (node (lf 68723570860077) (lf 7674638258362913259556) (lf 68723570860077) (lf 68723570860077)) (lf 130307766132933) (lf 3326269)) (node (node (lf 4362330141) (lf 8707908112678497615880) (lf 4362330141) (lf 4362330141)) (node (lf 1613893) (lf 140750776959046) (lf 1613893) (lf 1613893)) (lf 13429788191944845590572) (lf 3359091)) (node (node (lf 97318121824421) (lf 6051225688587089690638) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 127555966140476) (lf 1744981) (lf 1744981)) (lf 8523833403) (lf 1425454))) (node (node (node (lf 147337511141389) (lf 123156577386536) (lf 147337511141389) (lf 147337511141389)) (node (lf 3825639461) (lf 1261594) (lf 3825639461) (lf 3825639461)) (lf 1144037465621479582) (lf 3195149)) (node (node (lf 981886983818403986) (lf 114358336749576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 108862657576996) (lf 139100906021021) (lf 139100906021021)) (lf 61029942616135) (lf 3244363)) (node (node (lf 124255955353763) (lf 9445426597056309575692) (lf 124255955353763) (lf 124255955353763)) (node (lf 15637995717) (lf 129757136912476) (lf 15637995717) (lf 15637995717)) (lf 131407411994799) (lf 3359103)) (node (node (lf 6789194545579406164104) (lf 8191093037137563779086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1761367) (lf 130855037943876) (lf 1761367) (lf 1761367)) (lf 70926889361469) (lf 138551351017536))) (node (node (node (lf 188435) (lf 126455917625396) (lf 188435) (lf 188435)) (node (lf 104465954029718) (lf 8560172040397571784730) (lf 104465954029718) (lf 104465954029718)) (lf 141302345474257) (lf 3162395)) (node (node (lf 6241361933) (lf 8117414143935113560072) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 8781641061171104284708) (lf 8523358271) (lf 8523358271)) (lf 66527500755045) (lf 3178845)) (node (node (lf 125905692598437) (lf 120955675049996) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 8191237171017337569328) (lf 876623) (lf 876623)) (lf 8121131109) (lf 94568469331996)) (node (node (lf 103915728511141) (lf 96766553096206) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832853203) (lf 127556637229126) (lf 14832853203) (lf 14832853203)) (lf 9445872513899808129212) (lf 139654620758136))))) (node (node (node (node (node (lf 141839281831942) (lf 92369177608216) (lf 141839281831942) (lf 141839281831942)) (node (lf 130304007577741) (lf 103363622961166) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967070875) (lf 8560280150977884684358) (lf 14967070875) (lf 14967070875)) (lf 14093889002893577404478)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 8560226083593100328986) (lf 3825541145) (lf 3825541145)) (lf 140752589668560) (lf 3178785)) (node (node (lf 51131384569869) (lf 107761266884616) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 114361021104176) (lf 12953575611) (lf 12953575611)) (lf 1621361843598295080) (lf 3342685)) (node (node (lf 8412526037914533249156) (lf 7305703363693911605260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 8117459201921619902512) (lf 5436465223) (lf 5436465223)) (lf 7852564533) (lf 123155772080156))) (node (node (node (lf 1006706695) (lf 8264898035527627112476) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 8781587005880947834894) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709890977949) (lf 130856648556636) (lf 123709890977949) (lf 123709890977949)) (lf 70927023611969)) (node (node (lf 10268893319) (lf 78074452492296) (lf 10268893319) (lf 10268893319)) (node (lf 137451705696443) (lf 107763145932836) (lf 137451705696443) (lf 137451705696443)) (lf 59930430971941) (lf 3375413)) (node (node (lf 52228882915343) (lf 129751499767816) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575985) (lf 120959433146436) (lf 8657575985) (lf 8657575985)) (lf 16040960235) (lf 3195245)) (node (node (lf 22542605918217) (lf 9445624755439914237964) (lf 22542605918217) (lf 22542605918217)) (node (lf 1835217) (lf 8781695110963702595632) (lf 1835217) (lf 1835217)) (lf 141303956185273) (lf 1376296))) (node (node (node (lf 145137145552902) (lf 123155906297886) (lf 145137145552902) (lf 145137145552902)) (node (lf 1369129474381430828) (lf 7305649328194964455450) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 105784551419033653416149022) (lf 9445777921807710224476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 90169080578056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 7231970443788607258660) (lf 68723839311917) (lf 68723839311917)) (lf 134706081079493) (lf 3195205)) (node (node (lf 6509797401) (lf 7231763265011608305676) (lf 6509797401) (lf 6509797401)) (node (lf 15369674949) (lf 129756331606096) (lf 15369674949) (lf 15369674949)) (lf 139104127590573) (lf 3539315)) (node (node (lf 128104447402121) (lf 7674539167076483022862) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241820741) (lf 8781641074365243818044) (lf 6241820741) (lf 6241820741)) (lf 16980598971) (lf 138550545711156))) (node (node (node (lf 94568470126724) (lf 7084360466799689891884) (lf 94568470126724) (lf 94568470126724)) (node (lf 1098981675520925860) (lf 7231916395095520575514) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6510338141) (lf 3162383)) (node (node (lf 4093878299) (lf 129751499767816) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472861) (lf 8117504231320823922724) (lf 139101174472861) (lf 139101174472861)) (lf 131407277777095) (lf 3244369)) (node (node (lf 55528894308389) (lf 7305649320498383061004) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077637) (lf 130856782774366) (lf 15638077637) (lf 15638077637)) (lf 139654017663150) (lf 86871619387416)) (node (node (lf 1417261) (lf 103363622961166) (lf 1417261) (lf 1417261)) (node (lf 122060220809366) (lf 8781641078763290329156) (lf 122060220809366) (lf 122060220809366)) (lf 141304224768237) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 107761669537806) (lf 130304812884109) (lf 130304812884109)) (node (lf 1810525) (lf 120960238452816) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 5704687641) (lf 9372063005305799114848) (lf 5704687641) (lf 5704687641)) (node (lf 12416622745) (lf 127553684439066) (lf 12416622745) (lf 12416622745)) (lf 15504023779) (lf 3195173)) (node (node (lf 121508719730829) (lf 8707745983091911983112) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 127555160834096) (lf 12819325103) (lf 12819325103)) (lf 16712016101) (lf 3514795)) (node (node (lf 6912548903) (lf 8117414146134136815628) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 120958090969136) (lf 6375989319) (lf 6375989319)) (lf 16712114357) (lf 139648446742556))) (node (node (node (lf 1543626759) (lf 98966515908636) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 129751902421006) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709890928797) (lf 130856782774366) (lf 123709890928797) (lf 123709890928797)) (lf 141304359002361)) (node (node (lf 14429708439) (lf 8190993954647226564616) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 120957285662756) (lf 35738222026805) (lf 35738222026805)) (lf 59930162274341) (lf 3424567)) (node (node (lf 122606218043535) (lf 8560280116893024223240) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728433) (lf 130855037943876) (lf 141300197728433) (lf 141300197728433)) (lf 16846282987) (lf 3342701)) (node (node (lf 31338833158153) (lf 129751768203276) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 8781532987974186729532) (lf 14430150867) (lf 14430150867)) (lf 140754200363192) (lf 126455380754476))) (node (node (node (lf 11342520453) (lf 8264952085320225423400) (lf 11342520453) (lf 11342520453)) (node (lf 106114751783085) (lf 8707601877799440515098) (lf 106114751783085) (lf 106114751783085)) (lf 123710025162911) (lf 3383707)) (node (node (lf 120407194837147) (lf 90169080578056) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 7674728330355460833316) (lf 68723570810909) (lf 68723570810909)) (lf 9003074085041039229092) (lf 3342661)) (node (node (lf 10625756967207314882584) (lf 9445372553860781031436) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1468229559387799623) (lf 1818718) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1135037413930598572) (lf 3449251)) (node (node (lf 101716168319113) (lf 6493992582353198022670) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510330785989) (lf 108864805060676) (lf 121510330785989) (lf 121510330785989)) (lf 16846250171) (lf 138550948364346))) (node (node (node (lf 1216014783430770703) (lf 9298023798844391161900) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1396149973103722518) (lf 8191147086930162090010) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 70925010313297) (lf 3293455)) (node (node (lf 33537051025421) (lf 8117360100739585015816) (lf 33537051025421) (lf 33537051025421)) (node (lf 7084401006900703232156) (lf 122056797306916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131407143297191) (lf 3490133)) (node (node (lf 10773348927599102173218) (lf 9445471633052583362572) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127557309087940) (lf 130857722298476) (lf 127557309087940) (lf 127557309087940)) (lf 2056437) (lf 98966247473176)) (node (node (lf 33538393350157) (lf 1163278) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376104027) (lf 8781695121958818873412) (lf 6376104027) (lf 6376104027)) (lf 141304224653533) (lf 139653010145376)))) (node (node (node (node (lf 9463472261) (lf 8265096191712208519192) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 8707745986390446866446) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332555767837) (lf 130855843250256) (lf 53332555767837) (lf 53332555767837)) (lf 1153061708313116862)) (node (node (lf 1243039680132481042) (lf 138553766936676) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 16711688377) (lf 8560280126788628873242) (lf 16711688377) (lf 16711688377)) (lf 15504007331) (lf 3408169)) (node (node (lf 990895282651873420) (lf 8191246156226359771144) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 1540156) (lf 17114325167) (lf 17114325167)) (lf 1117020816129425576) (lf 3359079)) (node (node (lf 11342766215) (lf 8117450174931155845132) (lf 11342766215) (lf 11342766215)) (node (lf 6375989263) (lf 130853695766576) (lf 6375989263) (lf 6375989263)) (lf 16443547861) (lf 94569274638376))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 8707854072781503954958) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1008927827197329564) (lf 140753058660456) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224751809)) (node (node (lf 466969) (lf 6493947543058389352456) (lf 466969) (lf 466969)) (node (lf 33539064504349) (lf 130852890460196) (lf 33539064504349) (lf 33539064504349)) (lf 130307497681093) (lf 3522875)) (node (node (lf 999903581552459926) (lf 8560289124092278980616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 122059079008326) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1639378441399517284) (lf 3309935)) (node (node (lf 57727649128457) (lf 8560280119092047478796) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 114361826410556) (lf 14430134419) (lf 14430134419)) (lf 8389615675) (lf 139649520484396))) (node (node (node (lf 17985404941) (lf 105564391079976) (lf 17985404941) (lf 17985404941)) (node (lf 105564995961000) (lf 107762474844186) (lf 105564995961000) (lf 105564995961000)) (lf 140202699579551) (lf 3293449)) (node (node (lf 837756402579759250) (lf 103363220307976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187757) (lf 8707745998485074772004) (lf 106115557187757) (lf 106115557187757)) (lf 9003074085041038983332) (lf 3293511)) (node (node (lf 11208532131) (lf 7231817308207136849932) (lf 11208532131) (lf 11208532131)) (node (lf 15503777927) (lf 2097280) (lf 15503777927) (lf 15503777927)) (lf 61030076833839) (lf 3219847)) (node (node (lf 128105521225897) (lf 7674584203072756809742) (lf 128105521225897) (lf 128105521225897)) (node (lf 134155184283858) (lf 122058944790596) (lf 134155184283858) (lf 134155184283858)) (lf 68727732019261) (lf 126456722931776))) (node (node (node (lf 11678113926) (lf 9297996781644673400884) (lf 11678113926) (lf 11678113926)) (node (lf 1564839) (lf 7674728324857902694426) (lf 1564839) (lf 1564839)) (lf 123710025212113) (lf 3227925)) (node (node (lf 499741) (lf 8781442887394336833544) (lf 499741) (lf 499741)) (node (lf 9298010295745849426076) (lf 140748495257636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1071984270166769830) (lf 3473751)) (node (node (lf 125905692565667) (lf 108861046964236) (lf 125905692565667) (lf 125905692565667)) (node (lf 127557309087880) (lf 7305793455477668479024) (lf 127557309087880) (lf 127557309087880)) (lf 2056403) (lf 1245208)) (node (node (lf 59927477723173) (lf 130851414065166) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376087579) (lf 8781587036667273412678) (lf 6376087579) (lf 6376087579)) (lf 139104127525053) (lf 2031736)))) (node (node (node (node (lf 13221601413) (lf 136349643374616) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 9445624756539425865742) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492372788973043740) (lf 8781650092559614853200) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841377)) (node (node (lf 5838675991) (lf 76974940848136) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9445777885523826507802) (lf 1531963) (lf 1531963)) (lf 59930162520133) (lf 3178801)) (node (node (lf 6375596059) (lf 8781587002582412951560) (lf 6375596059) (lf 6375596059)) (node (lf 4362575921) (lf 130854501072956) (lf 4362575921) (lf 4362575921)) (lf 8255283307) (lf 3539303)) (node (node (lf 11745419399) (lf 108861046964236) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 8560289146082511536176) (lf 184724396580942) (lf 184724396580942)) (lf 1693423836756607032) (lf 105564391079976))) (node (node (node (lf 13355901063) (lf 8412526032412612132894) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 9445777878926756741134) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 8560289170271767347292) (lf 1826911) (lf 1826911)) (lf 1157564759124410560)) (node (node (lf 101165338640520) (lf 84671522357256) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 96768029491236) (lf 68723570860061) (lf 68723570860061)) (lf 130307766132901) (lf 3350935)) (node (node (lf 6509813789) (lf 8781695088973470040072) (lf 6509813789) (lf 6509813789)) (node (lf 178127595274309) (lf 1704016) (lf 178127595274309) (lf 178127595274309)) (lf 1639378441399468076) (lf 3391859)) (node (node (lf 92919941079177) (lf 84671925010446) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995625029) (lf 129754989428796) (lf 51132995625029) (lf 51132995625029)) (lf 8255266875) (lf 105565196386356))) (node (node (node (lf 94568470126724) (lf 125355600674856) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094074917) (lf 127553684439066) (lf 4094074917) (lf 4094074917)) (lf 1144036915530088606) (lf 3244301)) (node (node (lf 981886983952621714) (lf 1114120) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138589) (lf 8117459195324550135844) (lf 106115557138589) (lf 106115557138589)) (lf 57731273252903) (lf 3293515)) (node (node (lf 1351717) (lf 90169349013516) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 130856648556636) (lf 13356277897) (lf 13356277897)) (lf 140203773485231) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 8560027918612425900046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1540282755446358038) (lf 140750642741316) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 68727329366109) (lf 139650862661696))) (node (node (node (lf 221203) (lf 9298023806540972556346) (lf 221203) (lf 221203)) (node (lf 4362543157) (lf 8707745992987516633114) (lf 4362543157) (lf 4362543157)) (lf 1153045214564942032) (lf 3195163)) (node (node (lf 6241624093) (lf 8560136001704948105224) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 9445732855025110859812) (lf 4228341807) (lf 4228341807)) (lf 57731273498665) (lf 3195229)) (node (node (lf 125906229436549) (lf 127552744914956) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 8560172052492199690288) (lf 876635) (lf 876635)) (lf 8121131061) (lf 98966515908636)) (node (node (lf 97318390243469) (lf 8191147080333092323342) (lf 97318390243469) (lf 97318390243469)) (node (lf 16846135515) (lf 129755660517446) (lf 16846135515) (lf 16846135515)) (lf 9335178535360133824700) (lf 139654889193596))))))
set_option maxRecDepth 524288 in
private def p24319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c5998979053e2ccc513891f070e04b404180e701fe2a12041c91f025a046c0f8838706fa2d1c29d87250e4e1cac3aa87570e6a19f434486a10d760c7c16a82d307220e4c1c382470496052c10c8d130166020c45e40b385020bfc0c680b304492d1e2f08b40923f03dc0f88391070e0df41bd8b49123e14ec393872b0eae1cd43508703168210742398b4b08c20c7c306845d0706091c10c8566923f178448f4a898022061248fc387181d20de0078074853f2ccc1c38c1501ee2ccc14f8a89070e20da444c5db111120de18f823b066e20dc18f891f18312a26599829f071e0e1c23c8c10923f176c67d429f853e247a513c387072627b24bcc387168d247e11d872d866e0c7c3ec4083831a0e441c9837b05a60b5414082ff018a020c112429f96660e1c5a38b3307220e4c1c7838706fa07c45fb853b0e4a1cac3aa87350cfa1aec396891f144a289c1fd8d05063e046c07b8d1705a6271c14f810b01ba10e404385ed1a49247e691837d03e214ec39387570d421a2439287550cfa0e441c3891f1a0a046c09680f7063e091c10c8d130296345c05a88bc923f0c7c12382191a26247c03c811b025a2a240738d2c8e5b2ccc0f8837d17ee14ec396870d0cc60e1c67f897897ef174c599839107260e3c1c38c17144a289c1fd8bf6982f2ccc2e98391070e305c691c38f070e304260bcd23182d35062528c869a7f1bfc3724d3d8e4e1d5c3724d3b8432091a691cd05025e348a69cc6530ceb1d5c33a4d359a6a10d269bc6610d16055269ac3d1079e3492699c6410c7a0a5c19946778e9219da698c67d0eaa1b1237ac74f0de934be0ca82329a13116c03a83af1a1134b605a8d171a57052c694c67d0eaa1a1a693c6ed0d1b1afc3464d259a420e12691c3fb08f2183421a8cb308b13486297852d0af532d618f815097ef34143068435196a11625facc0b17ee0e545fa4c0b87160e246054d1f80fe024a68ec60d0acd346e18885c78b8e0a9a68cc01700c11ae63ab86b89a2f0dec65e4d1580c2019400e82129a2700d403b4d11861e343e2e782a69a1b11ec1d346658d7e1992685c60b0acd1a2e39a868a8dff1d5c37f42258d5e1d3c34d82248d5f1abc1374d0980720fa238dc71b0e9e1d82683c72b19021072682c3fb0c1a11e422e4d0381fe1072680c03500e933fe07d805a99fb101c06c4cfb88621f7267cc3a519ef092c67ac6a30dd5338e1be8ce299e7015c32d865d0eaa1d5c33e8653018a00040244cf188ea30a2677c0e519b601fc65c46838e6a1a0a676c471184d33ae2538ad099d306b46474ce399c60162673c53b18ae016a672c53b19aa1c12671cc570a7533861c68a2a99bf0e2c61746a38e1a1a8a66ec6ed0e0e0e7c1bd841a80cf002c0334cdb81ea015a66cc18f1899335e23883a499ab1c343964cd38706116a055c0ab07cd334602386678cce1d5432846e18dc20e02667c6c70dc9333602c8ccb873e332633286bf0dd9331e18882a4998b016432f80490cab1d2432a4cc38ade16aa660c7570e4d29b614d8c6a8ebf03f4536475d8ebe1d7265fc3f7024e031265ec07f018932ee65780588d8f1d5c3634cb9818a316c32d4cb79962015a65ac0af19670ebc1f44cb1868232be33286bf0d9d32b636a87490cd51ace3af86b2995712cc2bd4ca986160ce2653c3170ac9318e0dc826f18c61a524adc59504d51d46082895a8e9b1704308469985c20a2c2ca826883770a240dd45a18b2217ea0ddc1bb0b421a6439d87508d530a2c13441398d521d3209ac13504f204e2652c14d193719743ab86888d8316542fd464d8c9a1b0254bca9701ca26da39ec6f70e3b1cec38e464f8c9e1cf42b64853891e13d2354c75b0d511aae32786ab04dd1c5e2cc826a8de31c5c3af8694846f1d7c3784235846a09dc11b484d909a02520d1c1570345213636586798e6a19e2412c3af07b1180620080d88bfb18042b785fc856f209442682b710a522761d783e689af162c64d44d1833a125c279433b8ade15dc1eb40c189a215c426b40bb818209d405d4337867609c419b489b8b1a16b2443c8871136188444e4721803e0182195c331065609f2325c64b0e41328e1068ca1803a018a64fcc85193b3224394c7290d931d243644223844609bc34d874f0d5d0f6e00f806287ab0f542b983da8d3b07fc03141e58e761a720ccc19909ed07860f0827303c9326e14c85ac99330a6c2d74c978342325624784f29927162c2d44c91815e115c18c83e70aee1852647c1eb00b2091432e87570d41323602e8c8b81c210ea644c4a50685321e02c86498cbe19243648342990b129429c4c838cc2320639a870298ff12bc1a14c7d8366012263dc527070905c61a181710d9a1a4e386869298f3100c2bd4c778a4e152a63ac03318e708740364c71880e0e12348c69100b131be0d58c6d805a0122635c5890b5531a60d684a902d9319e14a83388de70f7c2b686f318cb1d6c39f46d18eaa1b42353c26f0d4e318e3af86aa98c300cc0364c53863217046294c5f8cb631763aa866698b71d5433e4c598cfe1d5c3344c578e5a1c34331469182da197c3a4869098ab129c29c43a987520f7a629c4510c621852628c19904f9313e14a80bc9133068427c4863913213fc43141c583ae071413e4329807e0d6213fc27f055e0ca2626c48b09c105ee0ba817b0029) (q (ReplayFast.packedGroup 6 0x1802710cc5b0189387e36586cf0cf2196470ec0950002011a6f7c07f1bdd0c4e2e683130c25386e0968d009c33081c0314e178932057270ac33b0a61378609284671bc1384e20584091c21343e096840700ea01e41c2800f0452343c06f4e11896e131c2bd4e0f805a342c6b68dc69c1b35e46ea86710e0d382e2ac8e098e1a19ba6ecc0271bb1381e0138dc70ca6194433f8c5d1bb1381608e87569c07067424b815c9c0302bc1f541db8a3614e20e3c1c703b537fe1fb83950a211cde03a873700ed1926324805c9bfb0c3c153422d845a08bc13e4cb9806a32e26fdc12f1bf304c413e4737862a1cda6bcc4671af137de0958df5870a343c06e4df387f610d20bcc179002937c613881369bdf047c1fb80c49b2303d46c88dc69a170e446854b4b82562d2a377c6ef0dbd37b66db83849bd7063c3788cd887e31ac437c83df07520fc420d4de987ea04740628d299a5205326afc3f5023a357c0624de78022061a6f2c45f08b6378e30684889bc337540a68ddf8d1619b26eec04104f937561cb8dd49bb702ec3b24dd9823a345c0354dd780fe02526eac12500d5374e0358c5f00ad37462938c709b9f06cc6364dcd804e011a6e5c4a51b93192402b4dc7816a011a6e2c20d1b87007402f4dc1840e01926dfc6790cc136f60f5805882c7058c04c4da78b1e369a6b4c0191ad136ee0f584a9190d36e6334865d00b136de29585290af516662cc826c9b6b0d4c6d9c21909b215926d8c5d3083136be5a3857b1b5b14ac1c24dab893a0d0a385c6d90e1536a62bc83e69adf0e446b74a758a4e29d26c3c3971b0d369e14885aa9b4b004c0c24da386a632b41db4da183d606ac662469180061a426cfc1b31b3b35cc683cd070091366e2a083849b3310242bd4d978e321c4c2584d958a92364e2f98b470709171e18785c69b2325e402b4d8f8a4e08042a54d8d83d631bc6c5c97900b1362608183c7196d361e093806a8a4b1afc2924d858bd615ea6c1c5ef0a9136061e383409aff081c1ed4d7d8c3219026bdc5d30a9132ae01084cb06951c5625d8caa8db712c438a86da9aa30e646a84d7987de106a6bbc66500ad35d632d80569adf12a46b74d7389520d0a6b8c165068535be1a184dd0d8a1b441a94d6d8da219426accd591acd35ae00e81ff00bd35a60e9805287670ecc04444598c1a11626b3c07f1acb03b40624d63815202b400a4d6198ba01aa6afc6830cda01aa6aec2a70b8e15dc2b783d90875356e2ec853e883f107c3818d429ab334c46a14d5782e6026424e8d55877a0d2a6a9cd07068535460138c729a9f186431f44b582b212d26a6c0b30e31352e01e821900f51d8e0ab80148d6f1adc3b14d49820601726a3c53b1a8b0dfc20e4d43878e0d12696c70d0ab1348e1de841a853f0fd414f4d0b89ba0d4a65cc0190396014a2b6c56d0d6e0a82630c22b00ed302e0e2825694eb139c2b2475b87ee32e23abc02700d51d560f98058896b12d4272849a8e9f08ac03c416382c6001a3a4c02700d91d1e01e807a8e8b173418982a68e8708741db4741824e32fc39dc00100d5156e28d821d0ab5070e0e181d504f91cc601e80748e470e1c60f470f870e0e8236ec52f1a1509fe17d827e8d8729d41c38c0a8d6f1b0c35b46bf8e9e1b72357c74f0d5d1af635f86bc8d0b1afc342467b8d7e19ea338c6bf0ce11b663ab86d88d1f1d5c34743f98e1e0fe2377c70f0ddd1c5639d871481671d6c05947138eb61c4a36ac7490da914463aa8510800f1d5400347098eaa1cc237dc7550e1115b63a3856c8dbf1d142b646dd8e8215b236dc7430ad91496391852487f31bec1fc43818dba0e0236cc6db0701191e36f83808a231b641c040078c8e001a1dbc39318c102ae1db80aa89af144426b4d15877a10da65cc0eb00fe32e402e4d078d8e194a5a3c3ff168d1cde113827c8e1b1c3439b4cff8456159267dc18d18c531960fc84af190d318e0248047050e318a378c6f103711ca61a187290a71196635f8658983f0e8460bc6e50cba015a5fbc1f915492fd623e83a68d5b178420e426f84de15b463286ac8313074413e4183831200340c14bc9807608b403b45ff8b2217fa5a5c12904f92d1e1fe857a94eb2fd41c78391183d255644c851683b7076c13e48bd84be0262358c26f0d861ac233fc7570cfd1c9e203812d11790a06140895501d2263a140c0e501fa29d2041c2811666020c3934a27836e01324bcc6530cbb1d5c32e4727871e2eea041c08305021c9c5df823b1a1a0cdc2fe8a2712f22f0a542c17d03c1289e5e489b5864e1f624bcc3270bb21f7239ac32717851c0e38187350d95247e1fd8436917b20dc06c47db8b961852396c5e10a750a0639687db16660e3c11d828101c203ec07f8d1513690a063ed8b33071e30b40418b33071e1f6c39681f1074e11841408c209113183c11785668e5b020c444823b08fa1cb2444c3a701051d4607d80e70ea10a061be837b0bc20a023edc7270106343411d83370fb60c7c68685fd16e21f742ee8b5c8fb708ec04187271a1a17f419b831f1a1a222418f8b610bc21f7239fc7df0fa6188c3ed472b863e091a393c0830d7711dc1d346a58d7e1a9233ec6410bfe162432142d3875e15ea14fc07f019108962d3827c81072ccc04182248503341c29d4225870e2eda059c73f0ad9020e599838f070e) (ReplayFast.packedGroup 6 0x8647224f7d87de0e3c2884f7b8aca15a418c852f08a2185277fc41b0712320477f4e6b83663cea712c38d1cd6399a3b1c38d1ccd1ade01a8c608b7b07ac02e457f860616f415086b70c0d04e62bf81391c491d4602087628b3b157c1c242818ea20a022bec44301410a262be8503051216722bfc57f04c13de614582678b2a099a7bbc637052e31aa7bac1cb0309182618b86168b6316c43044f73861e0aaa7b8c12515191abe58481ef162d163e24e8dc88523163c148402f805e00c43574291852216b26dac3931b693dbe357869b04411aa62cd86a89edb039407e8a8a81d703ac52e4f6b8be215327b4c11d023e28aa7b3c1f316a53d962fb854c9ec703b44ac43818d920e027b0ccad1a150b8e17183369ebf1bfc20e4f5d80de392412341818032098c0e78180850b091414282469eb707a43954f59821e3d327abc10b00bd13ae27581a29eab07a478b4f539aa208747a84edf98ba3b7a775c3971dd53d4672482449e9b00747a64d219a423a6a7a7c01d0412018a7a6c20900bd3d2e72f83a49e9300cc6854d3f9a7e10727a3c22b1d4d39b6736839c9e8b00bc090806a9e87046c18d8150951300245444f4187223c4a79fc48f09e13cf60258d39012535b66b6804a9e770e3401383a11cbe012279cc70f1cbe31b279bc01700c53cd60168c6d1ada342a799c10b1a313cc614682649e5f03fc65a4f2d899212e42bd4ccb999639fa795c46307120e8a794c48b09c53c9e092886a9e4b048c3ab4e4b8dca1b8c37386c70da2195472583429e470e2c1d1435187260d42790c4c909722d1a36dc51b0a461b6a78fc5271d361f6c1c247618ec2182278ececf19113c6e25f820d18ed36d60198c5d0da236d40364f19841e019278bc31f049535961fa8d648d5b03fc23383ef0d593c5669e85389d8b122c252851f1a9a31321a8c6d118ba00cc1a8806b07ba3b126cfc0271b3d3c4e01683529a2b038468a4ce383e6338a788c0e100ad3c3e38184189e1b02bc1f34d77897e1542383c41d1aee1c1a785c08707753c262c983d69e0f17c42a84f05865a072412c4f0383ce018a6eec3fb08f2396a050c0a1075100fe01f8ddc886f042c21b4d91804e3642780c01f069539f673e80469dff1ba41cf4335861604dc13a83349dfb332c02b4cd199a21d5a77dc0e500ad3be672f804c9def0a5419a4de78012379a77ac013030d3bce235839e9de3006c1a54eef87260d423b2c7650efe023c3c24eed871a0e7a775c1270ead358622883190c2d277e6b089d313be12944f04d619ac212a42578a3a9ac3285c2538a1490df043c02f402180420d2a433c1fb10cd21b61008e9e90d7009c6b0804890d32da40fd8b1a90cf07d455a486590ca21bc43482af10d92196432886b0572219a432c2b3058a2192774c1f103da2a92773cd53008d3b9605380a300293b8e1a18ccf073d3b861c6806c9dbf1b8c1d0474198b631741cb87408d071a0c3744edd8cba1b941d04edb89662d1a76cc0331d413b5e05480149dab0e340374ed39b762702768c38d07413b3e66783a09bb337641d04e258afe3892359c6b30eb13b3665d83409d97009c0244897804e3a82440c2471c920eda43dc89711020ae443d4cbf98b232fa764c50910a5304e6a08c129d8f146c1c585109d8b046c22d4ec3820639fc641841a9d83399c37286c71b013afe1f783890db13af632f865d0d921b941a0839f077a118421e4ebb80660d4a75cc3150465381e0718e069d6f32042104eb5802e3862759c10f1d63080c032435180660d426b3c3f51acd3abe34287069d5b0d04381841a99f7009c3a4806b0092011c182809d047a33ea755c02d06a1376666783408ce702d4071807f012a19cc62e8c5b1bb1330e30b861104e2330a754c1a109e5171600a819b04f9170e2e185c50709315e2538c569d4f00f403b4ea59912327c3648ea386fa1b9c1d04ea1871a0e84737806c9d3f149c2a64e9d8b821852745c65f0cba1b2463f8e8b06853a6e1fd83849d330e2c1d04e97805a3a567498d0a8daf141432586d69d2739643874e9186321862747c3bb1c753a3600e869c9d1700b432986d3008e01241a982871bd53a2629385488d2f06e434b84b09d0f0e0c2a54437880210da389c219076d1a5e38986969d0b00e41954e8388f2116273dc01f040e12f473d4e819cfe33247334e7f81fa015a73ece5f073d39ee02f834b0866154273cc40101b935866b086509cef12f463b4e7587061522739c5790a6139c6295852907a20f3c2bd4e6f8ce21bb2736c5110dc539ae3718c5d0ead39a608e806a9ccf11c41cf4e658dc60e72731cdcf1cc31c3c72fc6590dd9392e72583529cbb00b46c84e5b8bde10d272cc6d50dcd395e69f84209cab335437583a098af14e462b80589ca71c3c728ccc900b1393e1fa86d89c9b19546e34e4b89fe31b2724cc5d0d3d391e23c84389a5b149c2b346479a5a191a385c3430d9a1b3c349865902da000c02444478e16111a722c1a504a5390e39b8e41825e01d271fc6c7068538f600080449c7736dc2a54e39891e15ea71bc405080638421a2c4af068938d6019839300d538ce30685629c63340418a8d129c5f04c46804e2d843a01ba68dc0dd1a360362639c39918e538ae08580609c530f1c6c087031af1389e2ec847308413896141859c9c4709ec1194df79bee))) (q (ReplayFast.packedGroup 6 0x2d4c7518aac8053237c014812e805707c478b4029810600a474c8b548053020c5a988df0dca1bac37186e7198219d436386a30caa0d0c24f849d068216147ac80b51b8e0f0c0a5804d005200ac0f381b516aa2c5c28d8ec70e56086c29d414b816a01340d2801d00be060c070825b1fc5020e5a988df010604be33d8b4c81073d640a58ef307420e941be808308ea00f458b81f11d4a1ca424e8b4f16a22d5c81284e71a0a04bc0c4822d0b4e145a0a5ce471eb21bac37686a30d1a02d458b8b33063e1cac07b8d4b0295391e01690469b2f0fec7234d478a3614ea2d2c1f10bc203fc6a3408b8b4a145a003c08b000d1c662458d9709c102ce05987190d51411e38790459c9a1b9a821c6e71de51d2e327874a80a3014459f4df98a3641123d1c2190e5508b6116807b034637e2028c7a312f601445a94e2387ea3b1a13cc2791c4541063668cd50a7d190e30684790c8501460288b089ad312bc81841c7895e2afa028c0511ad240b46898219038d40b677983a1070e2fea0e3c6e50dd61b1c3518c7f0e5641040e34d699ad240b40528d00a05b0cf41b78d6900a2410c041902ca07b09cc05e502d9a26086481e81c69ad3014419e836f006a35a481d81c7890240b2028c33d06de005c01a8e2f1c82071c028837d070e020c8218add208b12bc0f68728a0870ab427d815f017a313c147829b0fee1f143ec8327027101461d086e50d8e31fc0288aaca08334640878ac8a07f360457640519a2608641d086eb0d461cac37286c7006a005c7178e41038e01446d580bd051e060c1048b16a07b0e8437586a30e563d6458b41c7838e014a81dc0171a32018c81cc10f042533d61d08cf5048940de3879035999e35ca137c277026d086e10d85b504dd40ce0e781bf04f940ae052827c8e5707c439540d1815203423eac11f204d1e8e815836520662e54689836520660cf40608c3315e606b425487a3068601440ca81df05261b243ba87d50dce05241d2503396122d4455684a503da3c741be87289d4731fc25781ed0d923a8c39450318a361ca2815c97b16122d4c8158e1b1a02046c1b2902f0d8a1b2462d86e70742345c52e502f99122d42815cd0102360d94815502d9fbe1fa2815d02b0d921b9c7798b4ea05736046448c2318563d642358ef31a322ef437680e10d1a32d2814c30f0465352e08d8d4aa04f039c65a50258262408e11787468e5b07c43964837825a20dc06f4cbd81c632f2810c3f52039407e10c8ea68d7b1af4397501d81d2106a80dc32708da054280cc3f51cce405e76386e2831307040c450158216100421d44e98212084a0d1c4e90345339635685e119c9404e66086a09af303e41e38d78888f0fbc23384468987130c2bd4eb98e623ae475340d18622034409b5011821204da807c035007a0dd20bfc22900f20c2c12a417982fe05e2806c1830d3209626d2c00b1b49402e5a18e291681402644c836109e5401e06e80871b6d40160fa8aaaa007320c02e4e4180723902800c07b001e037a7ffc3830a993ff613d803b0e6d3fee11480789ff300f41ac4ff7878e3ab2658ccb100b93fd67fa8ab69a6336046988d669277118c237893a9feb07d458f4ff3840a3fc62fb85509fdf32bc6c04e519ca20e827ecc5f71fb23fb2027c1d503b23a9c11482270e621adc01a8fcb06b213440274fed840a3d927f5c549070610d27f4c3911d55392e1c3802d1c953f9e1158d1d8a4e34727f2cfaf1de53f8e05a8dc70002024a7f0c02d1a153f460e48fd09c8700d472140c787ee047c0634cf188e233c27efc47108d62d62621c46b08ea310a7eec5670c0611227edc12d00e936662058d989fb30e0c21c4fd786823f5666783a49fa70e0c2a74fd184c6060a7e7c56f0aea134a628c03d0e623f2c1ac40ad8456149c67f8c610ace094c12a8079015a0c641498c509f9b14a42794fcb815e09f27e4c2f1019a0be27e3c5f11d393b5e2548fa88387094c12a829303c5013e01a81c3009e3b5a7e2c32d04b13f0e30287fa9f833ebc3874fbf86863ef66678f2a9ef3029405e4d5f81d2357a6f4c0e91bd134263988d089e4f0e5c7934d8f870e399a62bc1f918ad0a0e1008d8e82730a0c09c4bf783f62fda75dc4991f4933661c98eba853f03b414f46a989fe336216fc2df0d510b861708f788a5b18d453644b58a5a12d27ddc3431f73333c7684fb78ffa1f7c7dac6290ffd3ece7d783a09f6310041c24faf999e0d0a6c7c1d9003212fc0c18d8f030a055c0ac85510bde0d9427c8da70a2d3eb633080569f5717dc7cc4fa986863e9e6678e989f4b173c2984ca7994e158a7bac0191ee934561a08d1500ad3e8e1e383449f43007c02f4f9f87fe38427cec02d008d3e6e1c38f129f331004086843a9c5303e47144f97841e018a761c46707de3b0a7b0c5270ac93c463328f1098eb00cc1c98f6118e93e566808eb91a2532be6578d488e671b1c3994f93842231da68bc0e31a2d1a0e77986831bdd15fe2bf84489f2325e40264f8f884a0e127c6c1c504b13bce1c48ef29f17009c6ea4f8987de10727c3c1f31a81341e0db8d0719113e1671181369bef042c2008061001637da6f7c0e31bdd3876106854e8cf711c41e380b501f2337432c867b1c39375e0718dd69f0716342d44f818dfe330420d837f0a713dfe001816c9a4b0f3c2118d249c8b) (q (ReplayFast.packedGroup 6 0x644626873d0af9124e7c48291830207ec67389e683770c342b341818302321c097829103fa06ec65c849d09250a460c08c8720b20604550812f03760a440fe8cb9092700d47e880bd014a01d2148c12f030206ec14884930d6e0db48188b48892712bc148812f06da2b92148c12f037606046328c6d052207f43d842918d6e2bd20ddc181025e010c11d8f910032072c0fe84931a82321c24e84ab030a060c0ab8159099a304c1b1879709ea1ebc148818f03761eca266c18118c6124c0c08fee892704bc4f7836d167e06046314225865e09620c0c12f0a660cf40f3822509d632e42498d131a020db40c04493825e089419e853303ce13ac60f836f19721cc47538181814a08a405e818104c60cb47e88493099a15bc2c88fc905560bc260fd079025e079c11284eb06ca1adc24e8fd11c861b0c07a8c1f167d13ae0978d3b06da13aa69dc1f9025e089435b8ab720fe2aaa112c225025e34ec745c36d16a134ee4f78b3f19cf03d402b865d0dca3b42671c7631993332473f412f825e237a44bc1c504a504be112812e84b7002c6fa421f865a095a097cb511f22096c643849d025e073410f83610f6207f444b8ce304562f24008cc6100f2095c004801100720c2c8258186912f397444b8bf51a75225e5d88ce71805011e04f8046843f096c097836100b2319411d89ef1666087c745425b9f22079c12d412f825e225c11288e49fc71b3c3328cda912f04bc44b8c919a822d423abc0590cba1b9432d8c5d071a40bc3ab81411dd9225e0f3889704b703d405a8cdb1b92197c24e86550cee013412d8fe296770e3478e8b50912f04bc275cc651566089607a8dca825f2cfc46f812f2039068e2d38dfa82cb00ec0d1412f82ca321c24e8897067a00f459d81cd210213ac3a38f8909ce04bc2b48517015e0c641128c90a10331b41158b549677059402c865d0dca3bcc44b803d18da319419e8b3b0e8e2bd4273812f0ad2115c5774b3b84562bd20b2c8970476079c0fd9081039a421c59d907f02ca2c54128832f167a33ec8244b3b847608ac83f816516750236372865d00ae1b1c0465087a10207340f38897067a00f484484eb0e8e421c2738251025e15a464880af065542261159087a0fe2d525b3cfe516cd42066328897210208ac842d07f156d420611d908120fe05946328aa8a10307ec6328aa5112e00f43a381e7067a4204273812f0ad202bc18c8c91038a420e1978250a10341fc6328ab6a0ff3a6467dc6e50cba336a44bc8971236225c6c88a20912f225c67d908118c631940f3907f118d42064538cfb93de33ec631507f839a094a67dc9ef18ca13ec67d507d871a1b9437186e70cba317432a80570eae04ec6e64cfb871a33ea83dc5db06460b5244bcb3f11be086444b89eea0f303d46e450778c061cfc31286270fd541d628d8c9ea0e710341c247338e663222725ce4b0e1d41c62ed8d46a0df0fe4386906d8dd63a62835c3891ca141a6234839ca0cf0e5c288506583f22ab2831c3bd01c232da830c4dd1669417e01f83e506b1417628d8536a0b704045e24cd1804e334220cc3ef0831416625784a51565405e80b8e98a0af07ec58b50558bfa176c3fc505387f60d42673c51b0bb604046734e8b87263a2a817c05912f23732816c6e51982351a10fc399004e196c32f8c5d0caa01ac036821f008d32be65783429fdf35045164cfb9da21b8c3738c5d0caa33ea7c8cc65155935362dd8d4c9f1331b45aa4df386da237a631c38d1ca1087e04e8305043e318a69dcfef17f132c621a8439077a03846584d178802043421c4ce39cba30025e0c4771be500a60148b088f47039460b47558a260de220ac1ab1f2236f20a4c4671f1100a659f802916a607cc7288ce31d9a1d5432e86e5074a0e2474c8e530cb6316c33186a30292174c20a8461077a30bc6138c01087a34ec3d18d1715251e8e096810d0e8e1e8c5e04149805240bc5a987550cba1b941d2847503e639446718ecd082a394c32d8c5b0cc61a8c816836501763a9c10c824702921dda816d02d18062fe4682811b025a345c5414d3b8236050c69d8746a05f00a45a987550cbe1b248175051986612a4579425b834a096c0c1504f8a363212003c007008d054e236832702a541360d084f69bd7100406f43f987164092040c08100fe0fe20b2c3870e463f043878f1d02ca023637383410caa0232636c38b1ca1059636286cf0da219647cd8c6d1f3a0a1c0b28dea811b02347ce46db8a421b6a825c28b04f92a8624e8c8695372a8426e8a9aa09311d41d24d5987ea3562823cea703423ae22b0c5610a2d410626c86469d5f3adc7578d66a04b146c2ac501d867a0dc2767cd810e063ada752cc7f095e07dc7524eb787ea0f1c80e4ea58bc2410270fc4dd0a09352e23783a49a7b0a5c28b4d2b81560d6229fcd3d0a7d34861848232805300a459f4171816a097c07b8d2102e1347e07380b504be347a690c0050125335e08f8d2b1bdd1bce27285628de3146c1c88510878b0f141df86f28dbf02d46c083c701f2387a028c7d90ff60c3430b402980a200a44bd46a99d9e31fa1fcc3f90dbd19ee3728cd681731aa40c780b90de117b62f68d2087ef11c45c7402980522c22116cd81078e03e410dceb70d9506d62e782a88297047c1fb8448825f0d642738378810713bc1ac40298052) (ReplayFast.packedGroup 6 0x2c9241ecb3f105f33ec387478788222d423c0c35f166506660cc84f700a609cc7bc477f907a20a40b3882e812703dc12f80928d7b1af483d477b8cba1b943adcef317ad1d4e58981f5154d1b0e1028fc488230dac1ecc04f16490cfe208833e809f013c7468aad07b2193635b8b5487b30f6402780171e0635a21ecc3d916a5169e7d38c7e89af0cac12c44939ae61b24821448d9ae626b2027c04f12f50f6602782a59d6a25ea0ecc54d0aa214a426941d59c7e1a22027c04f03aa04bc680811b16ba38a46988a611c362d92027cd010b4e0cf40ea804f06da1adc68983a71a02046c11481d907b20a9470d8a5d1a622d32152c48d09050766027836d03aa0a940ec448d865e089424685f109ae3f3c6a741d981ea017432f86c9207d07560ea81e71a02076465c81cb092507660ea804f06da04bc5a981e7067a0f642fb8ff31fda3ffc24e852909a6165c0ec41d5982634040ea85a79972072c1008493814a313c12c41d5809e0db419e81d5040a17dc7f98fed1ffe1274294834309a61b3c2cb86651919075602783a708c20db45fa8d010236075405882a501ea0174330868b15922bdc191814e854b32ec12d41d5809e340435d836d054a10040ea80e100ba197c3648aad04b735cc5a841d59a2608a401a849303aa096c02944939a02344c1138b4a89133e2455943d9962e07d455642a582362d3c3ad8a5c84ff169c14e826d0ade16546a7404f9826344c1148227067a09fc0f3804f054a3e447e58cb8854b013c13f81e7067a124c68942898d8e0a0a0eccc8b1b91013e152804f006a01d4096827f1eda0a240f380570cbe1b240ec8b51201a40fa0ecc1d904b20cb472142a5809e00d403a812d04fe079c6898229044e0cf435b82890bee0f640ec8ff104b23fb424e84bb065a14ac1a1826b05561b3c78882f6809f013c805804f0d6e3f7c1528b5116ce4212152c3650d8633ec1cf404f854a09fc0f38d13067a122411482270d6e0dbc0278c51044a121a244c5f703b208942438f76854b09fc144cfd901ea372424e8fd484ff09fc0e58d13197208047c88229044e0cf41b78c97207909fe152803500ea04b413f833d06de013c144805501ea04443c442a58d6e2cfc02c865d0dca3bcc66f8e5084ff00d40ec8ef700ea04b413f8289840a3f3402a8f6d02261df213fcef7006a01d40968e4106ca07646898229044e1adc152805504762cfc07a81111d9a1e046e4877d077a093c3c18ce704fa09fc2448cf10f0d09fe24e877b0c36169c28b878b09f20a242b8875304da193413f877e99cf0fec6734ef786ca076435b86c3205e089477b8b3ea05f1adc1b286c3006a2cfc8178ef70bde01d402a8ecd00b233341de8ebd08c210d406781109f970dbc64bc731014a3c1413e449383963e4465c822709250f662fb83fb06de0e14294852b09e60aac1ac844f07c210d41ec859b1f960cb41784c518e62345c09b827518a2325c27984950af940f6100833d09270dbc39880a509253f3601a8075025a344c1148227067a1adc1fd85f71962113c81e836f06b23f341c2503d8bee08141b2895504b23fb424e84bb065a14ac1a182ab0d9e199402e80e104d60bda112c205044940c66648d8e9def3bdc666502f9fbe3332806c4a920f140160b38af096cf3b5c2548b669a2f17dc68b4ef788d63bda7f7c0df01b20b6416d8258988711c46214fe38bf239162b8853097ef39145db486797ee219a747c40102212c760138dc690cf219c58e4d6f878e30926b2c0331add345674784770cb61b1468a41bd839206f413e473b823a1cec6b24f8983ea2c6a0c5c18b16a10a0e1a1849d0aa1062e0c5836d0505163e13d903c85070a0c6c48b4c850727bc0c58c1305062cfc02c865f0d920d0c24e865d0dca3b341de8eed08c23fac2f780590cba1b94776847516ad0a0e141858f1f123f668028bb69f13079c7c48ff08b1f0a0c2c74fd583ce3f522c7cf8903ce163c7eacc7720fe3fd27e8c2011f211a661c3839e8b8b17140cf827c831727bc0c58d911b1224820c5c9ef025e08ec34c80591d9a197c36483430316237a34cc9ef182636447c481e71fe6154463b8b490be61a627e4c40118f5062e2c280590cbe19540c5865a9693235c0fa88c68d3307340c18699169209a27c8c1cd097e40346bb41018202279a7c4c49d20f12d26128823984e608e22c7cff30b1e2d227bbc5511ffe163c21c418ba05e009c7658287000e05840c549558aa2152c63b825904a614a47bb89549def11d46184e8f88ee414a11cc271047124ee49d892d08d224d2722c475178538ee347816a9a7708142a885f51c75339e21d877d0a8a0e12246c2051e0d062e0c5848d0d2d333e1cb8cd08b1f03842c7491f88ee247a648c1a10a2d31967438e8e989b04746b24c1f893a3f925a4cb491fe5304e0978b5296933f6424e84610686333c7764ae59faa0d0a09fc13f028e3342266c65b0cbe317432a84cc8baf179c2bd457d8bee153a266cecb1c8a1d22148c0271d960e34722806c83f7175c29d4181824a38d2097c181025e32420c0c12f030207ec7f18c89163504be097836d0521124e129825906120cac77b429185222cfc09786b70302415c7c44291967e0a4424989ef190e016432d865d0dca13ec2a98ecd18ba1b4477684cd025e13ae1b28b32899b33647778e35076e)))) (q (q (ReplayFast.packedGroup 6 0x15e42ba849920e5224e2bc857107a52186092811d153113f6449885f09fa2182449c5030a02224a05fc043017d077613b827103b9049e093886aa17b0e3439d8762a17738d47378698a17303943a0865b1df542de01990b29da339647684ec39ce23c0273ec02d1cf9325626e881c90ef0e0c6da45b7878e3b0a168c22f00f50b363638d72854716dc2f186b305450b2e2848c9485770aec15a82cd059620d215dc2bb10560b4443b42bb857a0aec41850b5859a0af4439497385620b1c160887690cf219c4b950b39baa39bc7794d299a5242760d58f05836e2bc2694c8ff035a232a580c11f1a51188e3128622838307ac5804165838205920fec1fd1e0940260d090088ab70e642ad44b989724272858c0091c5535de1008d769d8b12ac7624d618b920e12304cd610c1201e2857c0b51bc133961c38ce50e8542b662e8d449b4700cc30685670ac6086426c8da29a5337bc23580e3016a34a2855c47b177542a632e90a78dca0e92852cca31f951cee372873b0dc540d681a83a0a14712a457250a183560122781c4b31e05427e1a18703083942760ac84ed205d426e0d58ecaa1330e8472f8dcc912f318401c822b02fe225a6b8c6550d9235c47654e8598c22f24742509783563ce273ec3871cf905b60f6816c8f4b13743d25095994e08c2849c4e7212331ec847c563194e1f6a846c5790ae20f5a716c3991c5941460048076867f129428d8cc10d8e1b6419f905ca07f0e3478e439189ba146c1c885589f6f0c5c3094fb5a05a08ca443d05920a1220e7db8887207e18947da46238c3a188c441508b96f20f1c5c74f519ea201b26f0c0f91bc115762ae81a119cd42260858720a10f042c1038fa0a10b12747804db19e0215241de8db0a103083c437473b8cfe317439d507b82121c9a83ccfdb025a20dc01d902900f11cb628d872ca0db04b422e4e39880610141c1860d1d3e152c2b185eb1c7116962388e670dca1bfc66085a4a0af083c829c5f11d3d3d3622683a6892f04247a6419d833a125c27a4d45823a38d229ecd450a793066027818a8167122c0594b7396e607bc0f58ac696e72dcc0fa8ab8960307d458040a7814a029c03a446588ca30a42318c18a07f18743ee503da0ee1fba232c46508d2303a608cc31182211bc610502f8a52126a1d9c0a901960eca816c077062a01d2806c0f901ea26da805c44b07091d5e2f78e9e827f04fc0f387568b5716342d54e938a4e2cba62bce931f350df60fc8c5706fa39427f5c67f01893f661c687488f830f1c12f87c0830708040e684bf0305323e0d58c8e9fab149c74d4fcd83be014a7e5c04f00513af66e4805901c23af2760c4bd0a91090e72482429d5b11c476083c706f63ab27e2c3871d813e9e00b8f969f3f02d43b447c9836e3ce23dfc7bf0f920ae43ee4f919c921caa266c2c5056621d209fc38d20fa13341cf813f00ad3d86101811499cb31746724767816a1d9a266c38d099913462688056907308ac7b04837880e20da419c839057220ca788c20f00bd357e03f8d5e9e0712ec6d74edb8366013274bc0e514e120f607f883c9abb0f9c2bb8e7299cf12542794cbb81f2265a636c4bb1db52a6e02788e6917b07e463646ef839a12fc4aa4311821638ac200800b01b203741888d5c873b3c4459f86ef009e22f41ce8a9b197232ec6734e659f3e0f6a65dced71797013c4724a9b9d2e32ec64b802d0aa6371c73286530ca23acc33a86d11f362cac39083db0216081c54d8d1f179532ee19e8cba9d2f3a5c57848e384060f6a1cec04f0dde2cfc78888bd11c6391c7818f910722236447083db03ce080c1ce88d69f233acc47288d71f13129c0fb8f4183b633548364f039c8e32e2471ce471f1122f659f86ef117a238c7a08e6519cf013c673804f1f3d399601683911b8e19543738e6716ba35fc5934d0f809e2382673c3db120d238e3778b3f117a013c6738e471f22391c1c8804f11c6080c08483db12123c0c672c4711cc9238e723851b009e045446c83db1a1e079c47088d719ca238a1cec4710bc240b41ce4ce78722391c76088e0917b339c37788bd1e82013c4938e7b11b13e7e10389269e830cf47a048bd99ce1bbc7888b3f009e3e2445e8f918e42241a45ec6ef167e3c446738f890a363acc02780e102163a643728cc10cea233c45f807f11b20f6c0f38539093a3c0458b83bd11793e260278e990dca1b1c63f88ce99cf2cfc0168ce69e83013c65d4f119d1a1bba781c9091c4622e277bc12d00f5116e203812d08b53a3e2fb82889c87174c2104d6d893a3faa377cd6d0ddd38fe1fe8f9e9b5317bc2a84d6d9cba25ea377c04f11bd0f3637783cc99f73a3c21e4cf1840a12f47f84ce79b8e397c74c4cdf880e04b406c4cbb869a0dc265cc04f119d325e0d98f34991b013c4834c8b8bb2417236bc4dd0366129c36b8f4098a3080c084806496cf00b40d98d6d1a1520f62f084208f472c5c0b8cc7f0d9619e425781f702e11e1e24885308d6f1654136464d99462f6a027c04f0c99134632e86e51de510461b58b5087b31e8c779404f87b20d7c0278b32833313440ae8da906b1013e027841103321e1a267c4910a6215bc267419989ba0d3400b80350d6e20f403981990fe920f635b822709ee1fd2027c83d009e0da4592483d907a25ea559c475074520f641e804f0f02) (q (ReplayFast.packedGroup 6 0x154211bcf01077a3e842a780e11c85027e1c3870f1f66376462b86e30dce1614245818f0da2195425887191fd23e74388809f046d365672f8f2a8cfb149c8738d948c1f3a1412b81d7038a37ec30784810cf933de6a5832119ed44b61068e7706ed255610084cb06ee07344aa428d8b360a34135426785d2099a392c907009e283a2cbc5ef1eee079c6588ebd07061c92169c59705a544ae1fa8ceea25312043f44e0b8a36382a860c67f1bdd39be73790c0a24f1f6c6b086149cb30e1c72c870e8a071fcc28187f68ebf03943af4f6f87263d1471a83b702463dba892d09d173e06dc0d98ac2a24707c456350dd83ee4372801d003076d00be28d802f0a7144861c386991cb339641a9511f816a249a88ecaed1b1225a2788c1091e21446e0f88b16846f08dc1d44ff59fea260a0e3cb79038e2e5288ccf4f16e9445e5c28b9309ba2e5a88acfcb13b10bee5788af509ba2b72151c2fb0545444e583821d13d944467a78114a21f010c1ba4f95809e3e527b5c2051ed542d602788fa858f0b1c85a4269852a3de2051c0a304d111561da845484ff09c413f4da38726368a762c51b1d89417e13a905e9d5b03e47564cd781c6335a803c383200d06ee18481baa1d31c542a5500393d243a45814eb79c9209226ebd00308391a5675b8dd70282359a0dcc3c70ce5027604e869503714436002816a8163069405880529da306dc3334729a0b21ca241ac4051da120ce41982af058a20d2885caf103f207dc4c8510987aa0eea883c38f006604940358ddf1969441625f89aca207263c08c8788a0d30e24834498f81ee263a880d0f510a6158a10dc3c70436350a787c3c71e1e350a87fc4051e5943f621284311a35317e62f8cda931f03d407c898ea0db101c83650fb97262f2e5e58a2c95372e54211ca9b145d0f4e1a3859708460ec41e950f986160c2403c45ff8a8e17fa87bc3fb08713b7676e805a807f00fc1ac50f58ac606842b350f38996152a878c2031e6d43be0fa8058833b067400a473b871a1cec1d150ed8a4e158a839cbe520e62b4a705cd51043a0e6470550eb83d625d27cacd13032a3e52874c21d165d2d1e5a38c7aa1cf31b463d50e581f62c5a871c3ff0b8610ea7e9c38d199938fe71f8fd2912307ac728488f9ce23b02442c88f112218a44424e379c6e31ea0c3c28b0526061a870c1e71ca114de1bf8536a18f06ac333509f8212080c7d04ae5893a2b92786c54d0a96174c24e909e954317dc7b2854903ce2a8222ac4551e19430e29390c6a0cf0e3486142918d9e19643628c5d0521017e103805e9dff0fbc833487788c60fbc77f43518d8a21dc1a8416586c2059286fc1bd04ad19ee32e867a9997118c66550dd83da2dd286dc1ed03563d4a229c3b508a6103286cce351cde1c3a7f5cfeb0cd10d4636286c906a21b9c2308698a1af043473c502b87c20d627b8c403070916e625d85b90a993d8614486e49dcb11e47b84d71804e35c43358ee09aa706dc7a94d25a05a04da683c0271a0d331e6a98eca8e4b12746c14667804e3b2c3338c72805f0874392872f19aa00bc38486a50dd6156c12386271e4502f677280bc885710bc21584331a69314e2938fec8ebb0f6c7b087208ddf0f44692464f826e0c642b484f58ace125427a4607874e08ac7538c528b7317a42bd416584021bba008c22b02ca073400845218eba16e432785210c0d18be3178e9c8d830c5481542eb85d61b02412c0cd198d16362c68824a1ab17846a350d39b8a132c6558e710866387281cc3bd210937a61ed90390e411f3e0878f188f8f01fc6f446e18a360e643704761942a1e22359c0b50b77097c3b74445846601e217ec21d07323d42142c0331ea100be1c587250e121cbc3528c5d043a156c639806f048e0a1417e8ec7088a00bc2dd87608bcb0a8435985e48d571f1c15787ce813b0c1404e86aa8fd71fac3f6861d0fdd07660ec80c0a1a30db41b480c08f5b18743d647b78c3a1eda867c97d161607ac5574cbb81ea32ea50acf6d142906fe00c81bea133005c02f4f63871a42626dfc0291701304600b886e837f06fc0ab4a97952e03a454749619142262c0d9896086070c0c1514a159ec626a24a6c1031cfe36fc04d4073806a01ca147c78d0f1e18743c54269851e09a2232c4651821020e0208082830b013c4a68c191429055e0ab81849bd726440818bc4912b04646f5811084d309a42b9808890c7039452144fd89fa218c44a4197807601d20c9c1970325433600e8060a1971c3c72c8eee8abf0e0c22f8cd30abe0c5c23d86129da314bc1c24d11906e344403c4e0d81f23832667c125199d37560198ed11a15317e62f8dd49a2b0fec68a50c9994e3a72629c527179208ac41c8ec900f2159c6298548a18f16a464985890a9134de73f80fd1a6d43161c6811d218701ac62e86e30ec543060928e2c88870e3436286c918ba1b443738e351dde110c1cf41938326005285fc42d07a9418e2e486109ee30fec2f78ddd20c610e272bc4711cae399a1f5c73100ea00e41f54f699ed23dc44e445d78bae36dc2f584bb0aa1175e2a5854d097612cc2eb4f0591de2b0478288d091df23bc5cd81ab125d23be0d681b311dd41ce25784a717c533ae6758bd8953315e42ba840c8a7b1bfc660853c88db11cc2368c2089ab15bc2ba84d48c7718ec241449982ba) (ReplayFast.packedGroup 6 0x83c19b839b11be1c7c24388ad17322dd423a83230fa522b639a87d308d62d3a38fc20713de1be600b80bd9c5e00d468982331a5e09cc0cd80bd00a5148e72385228de324a41ce88aa8a473cdc46f43b395e2148c2f786f907661bc41b58aa68de31bc446643b38e3e081c46383b3139a3ccc447cd011a2638c47c243b3840e17bc1fd84791bba365c4ec8017006a38bc7208d0900ee0ecc11985c584e6171238fc8ad1b5212747d446f98bde122c56886f1897a223c780452395e21c7c37888d3040e083c19b85231d36233c1b58f330df1148e2a189d306d6148c4da8ada93a73b0c46646f191a6081c107833713a61bc479988ce93a7234c1fd89d9070a14ac2a28af7119e38bc3ec87f90c26238e31087fa91a73cdc467471f805a1c7c57b48ad9e6e234a38fcdc71cbe412238ecf4b21411be655386f18d621a6437286ed0d8e1a341418aa30d621bc455842838bee083c14146f194821f5455246b188ea11ac57f46a995b20e744e9453d83ee178407f853c8bff0eb4387455782363f72023c557008e25ea08fc28b04c9011e5a8804706d6047a274c04f1a3213a479b42c593ea013c587411f96a62d3402382c5023d0f1626a85fe858b2ab41e28b24823f047c162857f0d5215fc4f446a9809e2c0a2bfc4af1f5d148e4e9804f1571047e16281ed1d4627a4238838707461bb434686eb0d4603e4058c017006a344c680821902360914058814c818f0e1c23883a30dca0fbc376868d0dc61bec33f85a501d2388c08f80c7203615fa162c39b222a2b420aac6e50dda1bfc33a868d0842026c162815487e7080c0849098878b0e1c73386e318ba3d141db86d1006642cc2388faf22423f5c77784a303220ea41e286f707e61c742918e6c8ad73f145f8445d9f8a2b5a1f8c31f1eaa02c40aa43df93c23f2c56b4049870e1aa2023c04715e20fc4024813b11c9012657888e5005a363c87386e50dce1bb466086c70caa1a340248b6918fe2cac1ef845d0ad62ef21efc1a508e22dac58783df13e915ae4718b0e87e3011c61141af84761c8427483da8277363c3718c5d076e1b447cd8191070e3aac37386550dca1bfc7128121024600cc85984711d9637340d7813b07e1011e023914311bd11760fb90d488b3178468143df8e4208ac3a780e11e86095a023c04715da24840198387184a42cc1d690491d323bb42308c27184230a43068da30706116422e83dd02363aac6568e34875b00cc85983870dc61b9c62e86d10caa0edc7a28f251f363aac7658191035e1ac438f86f907be15ac1d686f109c11d1605a8cce834f1d0c10e8f90808f44cc1cd8aed1cc2011c456890912620e741ed89330406069c47e90551269011e514839b008e41243a28d229f43116c08a4745834e30a2023c39b073a08ec37186d11f3613645af88970456080c2b48745008d39864908e6118de2e3a4a1c39d12851b661ce8b6e817300b473e8f9b009202e41a1409d80663a643718ea118ba027471a45238a4613822abd13b169a1b6475a89ad0aae0dac75a89948aaf013c75a8d8f0dc6155c2938db51295155e6c786e30da2317437286c7009e3ad41c3895f1f5e128c1a0894b0aae26c236cd13b169a3e844bd4557806642cc1db8f4519b23bbc1e2855707e61b627d0cfa1228624927d0c207070e44cc8a2801f097a3e841a58551226303841de9130a28b450c4834faf9f5e363a8a1c02d208b41146c751418b8631e2056c2070159348e1ce8b5e952f31ec1f6836b1c6e37447788a971a4544fe1b5897ea27744d45a6913b227b1044592513b870e399c3738655227244ec89b88eca277439c46f5139870e399c3738655119e44de0168dc693b72bf45608e3b13b544d67e28b4ca2670e6c80e448b867a122a39ac31f0e6931e663c8384a263174c72b512f816a39f2873cd8f1cbe31ba801d003143139d62e98e748a4b1bfc07483f51c9e10742d9852499a717dc2a44287850e334a864c2050bd23a7a7f4c5f71d7b0e1c7f481e71d9a333475e8d6d877a11846b64fe985121b9434c84611eed1c4e62e87128e2331ec63687109b0f12a40fa8648997f32fc6c34e3b871a38ea260c3d109823c0229fc70f094e14fa7e6c21d1d413d8e1a88c7e9dbf14642b2441b878e106a36ec25f0db93a0e3a086e29c8717742378d3f1dd938ee76f87429bf70ef443b4de38cfa0dda053cf331c6200d400b8d011792328c7ea813704ea029c33e8fcc9af7340463d80cf1a310aa62e882a898af0fbc231841c90df086468948398cea1a3c6ab46dd835a3a6474a86e5000638ea10fc1d7043d19f62938c7b1faa19f463684e50a92360c86490ec8c1f12746bd4223805a0fec68284790446116217fcc610012018401c8eb304561d3c1fd8835026234d421581c51e02095c2608e850bf1088e08d83dd00d632b475541a784561b7444b820318c200e45e4874f0736183a023c02d070e1c3c79c87bd0f9a1b8c37381a7035e0bfc36886550446011c7554697840621ba0b0c83909ca19f2003c6e50dc61b9c363865506860d040248161000d190e1038e76850f378c22f409d98ae064479c8f63050e02720d1cd050346190a245c04307360dc20c7c3871f6637643878e4b18ae3ce424585850dce063c32a8697050e3e721e7c3fd079e3c2a38cc3fb1d051c461088e8686430c8442b44b18996))) (q (q (ReplayFast.packedGroup 6 0xdac89b88b087f70fec14144239f8a2fba1fdcca307673f145ed428399463092063c1a30506031c4bd43ad84163c1a063c387169a11c41d99143018e146c80c8f230dca3afc7468b910b4a2eec10484971e6e2302063cb4d0766031c8a18e8d070e14dc5d385a51e9e2f32063c53308e20e6c21180c70a363c8c291848b0dc9031e1cd85d7075a14cc1c3839b00522e0c1fd80c704122a040848dc28baf2fac8528938884714cc1cd8d8f0dca108c28d852309173afc59444239b1e1b9c32a86e30da21b94363853308e2057c59780b9873602e401443b3969a122c21183b306d6249c2628021077a0dac6e280e110ee248a29bc36b1251122e5a691430736328c2458bda8983328c622428383460a0c4bd43ad809e23a2141c283075a104461183ad1d1a0e1c21b88f30b4a0e1c49f88ff2032125c46144598bc214dc22c43ad875a0dac260452f918a125c48044c19d1a0e1c21188ed124224a42d2901911f6125c45f4423805a41145a643ad9d1a0e6c29983ad1c8e2f5421184379a32386c8884423870e244447590190b4a22e424b88f887f72e0c2d28bae875b3a34014428385060eb41d9cca318650ebe6518bec875b0eb423a847108c22f542628021184a30a41068dc50bae3c1c1d78fa0875b44bc32682ff86d6237a141c39b214a4072111cfc511c105862938161044631ea05cc23b0171088e3888c6d19a5068e4bd8047808e0ecc11184230346088c1418aad05fe14cc1d6865711a50eb646f8b01169d0bfe2998bd915fe22b2141c22303460a0c1fd803305fe30b461981810cd619546e383ac85ff007c17f908118562ef42358411124a3ad45c980f7220d10461cd804306ed0fee0198bd717b611ac09281810cd619b432a868b1b8e241c00b8eb521022de45d580f719690bfe29384bd1d823c0421987208507068c1118bf107360a0c5168c33015a029c6f1428385060bfc33e83ad86d6249a17fc2830982007c02182ff1cf61a5c05d8bbf04da1aca17fc67d185a2e545b48c6e85072f6c33e8bd88447068c17f82830bfe2c9421b801f0d2e104474d852f1faa0fec1c3839b00860eb411183771dda130423085f91a6917fe5788ad106d610ee72388c6886f3f546f442ff83460e6c21b823b08761c9417f90fb06d622aa17fc04f05fe0dda21dc39b00862c941bb89ef05ff1c84115874f003e3f5417f8479085e3dec284834a886f068c21b8fd51bd210ec7ea88ac88773f5484b8de916f110de57884370876128e65c89d888772b447ea89d905fe02d42308e7c886f3f546f48ad085ab40ec48741a383460b54211c03321662d3a16ac1a305063d8c55642839faa2d4a0d1c1a30a6627bc19e839b1f960dc20d1cbf103460a0c2118bcb0506108c1cd82d50945108e897846b18550a0e1cd8c1f0846333c141810b080228ac77986e50d8e0d041de84370876121c2f78a2e884717fc21142838736333c09a8a2b08d63bcc7f286e5093a1b1c51785270506360c2438ad7066e3da44214ccf8cfa00a2656c5271b05307e897846b0cfa30b20d1cfd5183e30cc7ea81a30845307e7ea839b005228ba0d1cfd5073644bc5178475005230ec5e48e8503452fc6578867d15e52da632a904295ff425c5b48c1f112e2fc41018afe983f2c045094bf1a16231825b4cb0116f92bfe57f8b0188d644ba57fc02d14f62eec6e38d391a3d23365338b0116f91f5623583a31a4e1f5235cca13160227122ffcfd5040e02b475a8c77183e22ba251c02914750b567ea84a3002e42040538a391402282477981e9063e097c07b86e50cfe1ae43638def05aa0d044e585d3077a4052251c93718f63bcc20086e52182230a04fc09f1e710ece02383b30946233455685ff164a104620888de919b128c72388cd1286294c1b590fa94a714cc11d8de89287391c46f48cd9c8e14cc456c9070e4a40ea447ca0f073a2de239ed03b1199024e0498bae8caf013c6f444a38946169c556409d9c76169c04e44a380922bd21d9c3b316a5024e33a80928767011c1d984a316aa195c39e8eb5120e39ec492473d911e007c84088ad11be0dac5c9873d177922b6578836b119d223e5688907002e42045bc8bab0e7b08743a18e491eb5195e1cd86570e7a39ec8438e07151d1cf602183708caf195c8638b79003e38ac38fce0714a5195e5788657097a0f6c3908f01115a10cc76044a3808e0ecc1cd833d09461c7c75a83708e3f38ec58444a3808e2bd401990b3094617bc6178ddd1b2e0ef40858341152642b436244a38946138623a8c3c894700cc85990bb0d32448409086e50dc61b1c62e86d106820d0c1db8eef094606460c883a90e7a138232bc03315721d0c726866a87670ecc5a94523873a00a2245cfcb128600a21d9c3b30cae148c245871f227a17bc492888f120d195e291848b0cae1c7a447c8ad1d81195e10782070bde2c5c89b86570d462c9457f88ad1d822e4a245c71f040e122c46f89ef1e661be44474adb88d630ba38fcf3707361c7c37885ef0e3e154424e839b16d22b6c1ce8a0f1cf628b25b4c02d016a3b9a38fc8df0bde1c7c5b49081003e2c925b4d137162e195c3518b0915ff06ac7aa4adb97ba30d425e8da88e3f44dc32986550d8e1b9c1a083431ada1a62291ce470e3e148a56bc73517320c8c5ba49d3941e234e1b58a2c915b150c761471f840e) (ReplayFast.packedGroup 6 0x40d452641ff83fe0c066518b5283ff07fc11d80ed0bfe37a407689ef069a0154023868304760b5405386f9169d0b561a6829f873613ec1bb41ff81da17fc14f823b07360b5465181fe85ab03b42ff829f194628ba14fc34d00aa011c11d839b06020a7c01482d4853f0d3402a804709f608ec1c3829f002e3cdc053908103ce0d3c5538b130dba2cba1a7cf3703ce0e8481a86eb154a1a8c18f886f048d0c064e6903713d10a8645c903511650a7e29788d881db2d34058c0b10eba44d459240b19612297407686b30e1e1b9433f86ff0f9202c489a83871c9e359c14f8301054211c485e90211bde0f041e4834f13de10dc5a7434f99821bfc2df88e70a3a130c2b642a18e1e1b9433f8d6702361f24336871311b103b665180b196121acc89a85250a0a03b4520870f08e203e41508a61137e07b405842a18e1e1b8c36886e5198231d476c8cd914c2298c10c84d903da3b7c62a40ed907a2ab438786e50cfe359c14f8301070e393c2df80ed00fe005c37186d10d1e19d437f81ad0dee0a8435a86f508e240846f783c1079202841a784db0d7d20f638786e50cfe359c08d866d0e2734044f4466d870e1c3c3728e4f0a321b8c3688c751db233646d98b2e8a0b0ebc33687c9118e1c3c372867f1ace0a7c18083871c9e16fc076807f003e1bac325868f0cea1bfc0d686f708e240841de83c107923c0424e850509b615b2292c6b30bf21f241d7852511691c4608281e904be443437b45258f92231c38786e5070e14cc375864b0dfe06b42389021077a0f041e48f01093a387c28284db0a491bde0f4825f1aad0ebe1cd84fb075d1ace02a834d013919b645a9097148118de7418f2a8bf3005c2fc45ff823a43622fccf970baf045403045cd806632fa29bc6a308d61bac1d24535806642cc74a8ac31faa2b12297c8e5206e231a291cfd5172113968768b310c1a2ca2262c1ad098a3c5c58c44c58d461bac38744c388e207321d9c70f0dca330437f8471076513060f681e9177d12d637586a3035a3d54589448b8d463d5222cce6311c1110e0d9886a884706b47aa43fb83da2c0a1d9c1cd162d0ebe1a6837286a3374458642c580663a546248afb1ae6110c1a88c408507346479b80e103ce02c20f2c22103ca1bda129ca03116231bc4f0422388c628aa104c835228217ec2728e3283a700a44fe40db914e00a446c40d9880a0e1204fca631c0e23a204ec1a3013a027c4bd40c7880e379204fce8d169a027c06380d9006643141c38a5f092e2c3c2d28b1a81b3088c1b580d91f8a2c0a06cc033218a11c41c385a507461b8c62e86d11c6a046c01990b303a60dac25a8eef07ba3f1452b8b291626101c104810908be036c06c85cd010e130c6d24223806643142388387044613143908f0101c20ef472b8cdd0bc2196412942239b1e00cc37386551b8e088c46c40c79d1a2d3404f80c7070e0a0c1b583af0b4a0b121d7cb1b04123cda141c3871cce1b9c32a8283226e2392141c3871cce1b9c32a86e50dfe11c42628f01077a408441e82538306125c89b88d68307391c45a40c7969a027c063818284a30e6c0dfd0a513c9031e1c38e671f8a2c0c37286ff08e214cc1c385a5018e03a41fa8e4f083a14d44f480b18dda1a3437586a30161031e1cd8a79092e031a0c1cb4d1f8a060a063cb130052279a05cc04f1451027e1c380c7013e06fc05c8c32837f027c0638ca31f8a2fb204fc09f018e0e1c78d81bf06d6399c37386550a4506fe0638f1b0765031e06384c08173149c6e284cb195644c470e409f813e27d478d8a2e813f027c05c81bf1866149c10690f2837f3c6c1b59143124d02e604f839b037e02e485283ae817311c42a9815f070e399c37286e30dce1b1c368865504a202b45f680b9127909466518250837f3c6c0df8251873607fe0148bda813f027c51b8f1b1469027e04f81ff06d613020ffc09f0736031c8968c44818f3c6c612409f8736027c1068f37018d027e622809f037f07fc44b40c798f63c6c106892f225e11d42358c471c7230fa04fc02917c902760d180c7013e02740df913f1c8e227a0dfc97d1f8a25d204ec09d037e09440198c2308e243141298f230dca1bfc6608a5f092e073458d4253870e2a7424b8bcd0b4a3a345d34251870e28f451a901908e2399c4e586e5092e1bfc6608a09039b116481c883c837f27d45ad842319ca3a347e28b7e813b0e1c04e84c500420ef40df803304a211c48628e670dca1b8c37386ff18ba195441e83b70432094c672911903fe07346b58b1701c2427c8418e2714c9094e1b58dc70a5d09461b58e4711c106fe2628021077a0e1c51484711cce1b9437f883d1e9e2c5a04ec09d1f8a2c920c1ce4711b105660198fc5208a244204ec159184e02740e980331c763a8410c8b0b03fe094a04ecb27013a23820acca291f8a27a204fc0c703460a0c04f897f135e0e6c1b589551352252c1fd8982813f068c0638283130225fc0d180c705060e1c88289a91296027c0e9898307f608046bb81831eea06fc0ac84f90a2e369c31b8e6704a21c4c37143fb99ca25c204fc03302be0fec67290b31fa2228404f898487f700cc4ce88a52166027a141c3fb0506122c29b8c4b147633947468ba48a6f0e6c5b58a2d19ca2c3c75a837689170e1c1b58ca31cce1b9c32a848b0a4700cc6e388e68917)) (q (ReplayFast.packedGroup 6 0x400a02fcfc515b1011e1c38e670dca1b1c01990b30056017c6b980471ba22ca202fc3871cce1b943638033216600ac22e8dd11b022b52002c04900aa0d3404e80330056007c04b80b7018e2d7406d909f1d6a017c07080051d2a24ca002c0331c1e2c7405a81b3178e194c12f86750d1e3cf404d8005077a42140b740db869a015404e8049012e031c5ae80b700663a545ce87c90e1e06b449986eb1f4e1a8c7aa8bc6818f025c024802b216e2d746e88b58816f025c0248055069a02740158afb216e2be46e88afd18ea383c5608eb511a1028601990b31d2a2be46e88afc812f012402a834d013a00cc015838720ce399c8598e9502361b8c3688cd91dde137c04b813b018e08ec84f80b701422efc75a8900816f427c11d834d00aa02740198e9501422eec6e88bbe81431b8c62e83b7024602dc0f280a0818f0d3402a809d0dd6025c35180331d2a031c5cb80331d2a007c0d68f5516de3c4458f40c7869a015404e86eb07ba025c351839b01b60d4406340b78dc603e462e847102aa02dc7b740c7818e2e8206dc01f035a3d540d78dd11e222eea04bc0331d2a2adc55a8dd11561012602a834d013a00cc1c3870f21b242cc74a86e50dc63a848658e590246048466086750d1e086426c84df0306025c06d804917ce08840d840db9e3a2b4a04bc0331cb2137c38786e50d1e19d486c81210246432c75086e31d2a42cc0fd823b012e0e1c06d41fb8066396426c8ea104321c3c3728cc11d2a2ab42bf8b2f0363159428c83fb18a9060e02a834d013a00cc72c84df21960f7438786e50d1e19d486c81210246046c75086e31d2a42cc015839b030606c411081fb15f9088611d809683f7031c57c41b18056427c1d9418380aa0d3404e818300aa0d3404e80331cb2137c38786e50d1e19d466090d90242048c8658ea10dc63a54859802b155e06c40f680968363315428c8c7116b1060e38786e519821bfc01990b30056130c390810916ea2eec6388aa51dd2146462a40ed8e422b4206dcf1d154d024e74a88f6808f1c3c37286c7156a35cc596402b81b6391c0768093008e00ac0c181b1116a013c4e441b18a660e6c4e0802914ce391c32b88b6808f036c0198183012600ac02a834d0362011c859870f1d2a436437286e31d42432c72c8a51060a048433a868f09be025a0d8c0330306024c0158055069a154c02390b30e1e436437286e31d42432c72c8305024219d434784df1496025e62e84a704423dbc34d80b704ba06c437a816f000a0ea404b41838306036e74680da83070d3402a804709f6104406d81831d6a024c5484183916a024e72380db012617fc7468183031b013c4f74183869a0154023870f0dca19fc660839b114e060c1ce88e883071d3c630811b001232f403188c706fe079c62a4093805603b40c1809300fe038c0c68043153635142e6866b18ba1b543718f491dde41245b78b6516e202ce1ee8718812702cc6bf807f01663ad40c180ed073617fc0fd829f1d1a0e7475988e9005a371c72580b50ca6024c354429f8bfe0a7c7258e0f14310a7e75a85ff115507ee1038eb501da02b47ea8c77093a07ec72586b883f722a47f288ae816700ac5ca80b3003e060c27d802b01da42045ba80e7031a07ec4fe80a70df21a0c5c841fb80fe0d346a285cd0cd61b5466c8523222d063616a8182816700ac1cd818d0bfe02ca0c6cca300560634581802b01da060c0fd829f15463b5c588429f814e3f540ffc9cf092627fa0fdcd450a6a0b34334418d830600ac0fd8183194600ac0c681fb9702392c47a418d805603b40c68e4b1c1e23347ea8b82831b23ac4648ed7095223dc7f28fd511e1060e06d834d00aa3a340d140db80562c22059cdbf140500ae07680db03f63d6453980b303fe0e1c1d080db0306007c37586a3063e00ac39581a5043206344e4803500e6014c0528c4f0fb106360ff838707421bac35181f1005603b405986e51982391c06d818d0dc61b4401990b319b22a3427f85390a323a6a0fdc0ed03fe294c059418d917e0dac54740db83fe02cc1c383a10dc6317437586a301da351406d8a531eb22c5c16a872b0432344c4f740db869a01540d18f5912860dac5de872b0432344c51640c9821e3462059ce4701da03247ac838703fe0e843718c5d01b60a7c52a80c9073602cc8528a568167295c0ff838707421bac351872b0056063437286c706820f2c1e189c9070e0e8437286c7068607c437186d1198238ec66c8ec503f602ca14fc38703fe0e843718c5d1a8a032406d839b13de429459240db83063514299823b0736036a064ce47069a0154023838703fe03b478e8a57070e3c741d086eb0c961a8c372868f0cfe3304299823b081e01fc071873d03da129c0d68c550a7e3d540b9850704960dfc28f85830c520c742f280c883ff391c0ff834f054207fc548834d00aa011c00f823b01da420414f8437139200d468c80a70df20384546846b0a0a295221bc0ed006631d48598a8d1faa2a4a150c2a103fe0d3e6518a60854307fc02a8387069a011c150834f14fe40d4527434f802e0d3402a8047047603b41c39081086e136c01a8d19014e0384292850508d61be41a74505874a1bac37686a30d1a1412292ca71206a290a282c3f11481136e4e29035137910de1c3803318ea42cc1a78fd5150240d4528434f94f6) (ReplayFast.packedGroup 6 0x63437840a19baa2d5204dc38711222c2204bc00506fa2d4a040cdbd160501ae7f58e3480bf0ffc1c2400580e6017c11d806b025e00140c78080800b397402f839b00d6062c1ce9031025e306404b90ef11ca238400288e702c23fa4480409780be0e6c035818b073a40c40978c19000a197c32e86c90dca0d0c34c8ef3093a11d404b892d126224cc7f38934812f0e7404b893d127e32b44a0409780d208ec54d81610de1020602f806b1832237a035caad00d640c45a6406b96a2017c03581f9010204fc5928b5319e20dac5a4408180d607e40f380050102025c73b8b52812f026c5ed408180be01ac0fc8005012e0e6c36c8080813705844f4406b80be00140358097027e0bfc5924097812e05844e98e5d1155025e11d839b0136223c5ee406b80b21974372865b18ba0e1c03580a1027e060471a811b012e0dac4918d05156624aa04bc0590cb6317471a813f006601ac32e86e506d624a44938f2308c2025a050c0590cb61b441c380a1031a41ac46f8f131d56333426c83dd08ea02cc115856916ae18345a740b394561c6451940a18736026e1b58e5d0de1020651788bd146101ae02c865d0dca197c33b865b18ba198c66a840f070e2f6c5598bdf00d600cc0c08e3517ae046c6828bdd01ea0202035c38700b219743728ab317be196c368906b00d61c945eb80b31d55025e02c865d0dca197c33b865b0cc63354332840f0dc2351c79183ed0ba6110421c80e1010102360fa89e680d72f6c45e8bdc80bf2c24039806b00be025c002911c80bf0234035809700be3af42fb8e531f82079c0f7849d18ee2b2a02fc38700be2ad2046c38700d6017c71d83a11ca21c8c7e08dd90dce079c0f581ef0caa026c05080cd011a16141c380b8811b023446840cd9f8212747f8808d119502861cd802904a5026e1c3806b1ca207ac7e08723013601ac1c38dd90b0a028405cc3bf082e104c36d8e6c81430014867409b873638ec1c3805f067a39440f583df1f8212740f781e71fe22a92035c0050136262404d806b172e028404d80b8818f0fdc1cf86e50cba39fc5c740b9971e332474c40b78cba39fa050c09b157e026c45e80a1070e2e545c984bd1ca2079c0fa8ff116e9028604d8b7881033b1c0ed8d470b6a128425680a10102058a050c3ab079902762f3863e813701cc556809783d6394a035cb0900d62c941c38097013602741b580a10a4e31ec1ff83fd1c223bc4058c4290a91028602f8c32813b363446f409b812e3634002838711be36f432e86e50cc232041b58c2300be30cc7958c2b08e22a5a04bcaf1070e025c57990e11ced01ae0028995000a262400289ad06d601aa04cc5eb0a91025e1c3805e80d700140359097113d024e6158d1d186d01ce002897a80d700144b4405f83e63942015c1f116250016002802b1e660014015810b219a017c02a834d075e068a033c10b0802345c21c854500ce346a02fc005211200aa002cb4d000a007434e8ead00d6017c326800480d7017c00280b11d5a0e1c58185a5092e2c4a02fc05f0602001202fc0051d1a001402f870f0dca1bfc66084c30162125c5ba806b0e1e11c4141870f0dca1bfc66084c3092e281a035c005092e01541a6809d0e1e1b8c3688c5d070e0e6c0c0803300d601b48658cd91e922eec08d821907ba136458f8407050e159202fc70f0dca1bfc66084c3000a02c424b914311ad012686e9122808f0fbc2318d3f1e5500160028047009202e402f4049808e017c5c78f3703ce00ac68c81090d66012402384c480bf011c02484590d6501265768047800a00ac1c380470092025c35984fb08e2399c37286e70d8e19546b98dcf191a22a475a83f313be285c29e8a048093011c01583870d66017c1d78e670dca1b1c6b9804916061b943638d73002e2f6c78884b480930e1c73386e50d8e35cc0248b0280bf0e1c73386e50d8e36045534047800a0e1c3598047012e017c11d8e670dce19546e780731d6a2a6a039c3871cce1b9c32a8dcf1cc9017e04b80470d66007c002802b070e017c73386e50dd61bb437f86a30d1a024c78880991c363cdc68c81e71612038401a847101860e6c0d683f1049609145dd8327043221dc0a4848100e6160415180cd0f9502664fe802b003e3c441c38e670dd61a8c0d68f55140d024e2748a2e80bf025c02386b309f6007c0158387069a399c37286eb0dce19d435186551b9e239c788809b16ea03fc12f805f11ee024c26e800101320ef47808f3f098e09b443e405f9ba231ec47884090816017c43b409b803e3c440d68f5511ad025e015800508e20e6c89c89cd1c3644a202fce111aa9011e359800500561c3c37286ff198211c40e680471cc6012402f909f216a279a02fce630a66235427489e48093129c238870f0dd6192c35186e5198207b40d68d5b01f214fc62a824b0a0e3e042ef85d50a3a0c941e0874b0b3d011e0028533005610ec27489d8800b00ac02a834d013a012400280470136017c04b8eb5014202dc7078ed7121102de5f38e4b1265025e03489db206e2dec63a8be680bf01541a6809d00920014023809700bd026e1628be4812f00cc015903717ca37448598be080bf0d3402a809d00920014023802b15f642dc6e88af8808f00cc74a805f008e056475a856a80bf0e1c73386e318ba1b9436380331d2a01a4023805f1ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x39477d83cb0cba1ac485340db871211ac77e80db1542218a12dcfd51f922544341896c83ff006c4b480b915d903ee168801b15b902e633d8e7e814f013c55f401b818a013c00d807b814e0d4200dc0c50036104c4bd807b06ca013c07d80b91b7903ee07d84a9172503ee6e48fe50ebe03947ea8a6e81cf349403a407b92f6104c062807b01ce0d941af8bd881cf407c674407b809e0d7c581401b818a013c1688fc900362ccc1b2807b01ce433c02c865f0d9235cc61140e79cfe02e632f86c904b501ee7e4897d08e2428c4d6401b8a4e31c40628fc9006a013c00d836506be01ec4cd846317c60e24740407b960601ec3bd8dbc80f73f2458181ad0a4e265c4cc847107120fbc79586eb0dc61a8c37d807a80370b447e480e7003636f432e86e51de60f34602401b9f92149c4c989a31342006c1c2824b1e560d2c37283bd0dfe39d405c40e7809e2e12062cb3f08260d9407d8eb5002e031407382d51f9242047ea89f503fe0e844ee89bd13a20e243ea43a1895235cc0d68fe50d9a122c5dd42d581ce104c1b28a2d018a039c16a90a313b10b562388a2881cf031420980fb002e3ad41b280e71f9242047ea81350742218416a8fd506ca30aa16acfd508d63f9424e8cad15ae0cdc16a43a181ce3f2407d8fd5026a005c840838d018a3ad481a8fb3093a32b456b83370d620b5408e812514990b56243884281cf104c1b282d501ce308c85e8a8e81cf104c1b282d516b6104c16a83651ba230ac3b180e70dc50b561c680c505aa40d4576838d206a42f452542d5871a031429383851ba240d41d086e318ba1bec16a8af908d60fea16acead0189039e23886fb18ba149c1fd8384818b104c25a841301f6005c75a836505aa3f248408fd506be03145bf8a7d175a2fa443080e708d61d043439026818b149c1c2835f1faa005c8408fc9071a0fb421c8423023a1d6c37286e30cfe31747348001018a039c589442394f614dc211443986be3ad45bc42d581f6104c1b2835f05aa2f8c23884390e7629f221cc47106ca3ad45bf84391ba2118c5d6812501fe32d434586e90ec50b5620980fb06be0b5421c845c85ab104c1af82d508bb29e485e8bd4884729142118a7085ab03ec6e8841306be3ad424686ed0d1a11745698ad5158e0b5455c445d81f63ad4209835f0a4e11741c2448d8ec63bcc5f0445d9ba23f7c1d286eb0dc61a8c62e86fb07f62eec2118b7c87f70e341f681251daa0f7e22482190c0634b207dc41306ca11747e480fb07be0fec2508c53145a123476989bc89430d947e48a2d091a26f425089c2891b039477d8dc90796197425486e52092278a1efc45d1faa0fec07d845d1f920f7c4e283d914250fee4a580fb882611747e4836507f625ec07d8b511dca104452580e5182e412457b40fb92f60fec209845d1f920d9429380fb10c20e141f68cef06ca2a3a07dc5271542104407d80e5182e0f2c3588eec81f7290c52680fb09a10fee22e8fd508ba3f244bd852707be12346298ad1071a0fec08e80e51ba6015c1c280010cb60fb471043fb94f6299c23583fa891b11744bd8fc907be12b42468a4501ca1d4c02d44ad8cb612b4072874117ad12b67e48a78891b43bc74b805688bb104c1b2845d091a12b44f88e7f0cbe276451686c91ae512d61af8a0e895b11744a5448d88ba0f7c4f4445d88260d9422e8b4d19c61232250c0fb1b0d12363b186e50d8e12344b444999c060d6222ec45d08260d7c5ea447586be2b4222ecce308b9118e1af8be888bb104c1af899488b33ef46b942d588e20b52220c473023a3aba21dc273066510e600b8f1087ef2aa458a81e916090a8e55483f712ed020e151840d076a020a20dcd430e06106a21bcf2b17ad106622a8358882f08442a8441385a22cca208c38d20690fee0f58fd287ef07d458a43f385a22fca1f8c2d112ed0ece29383851c6e0eca1efc2d10f010f367958bfa879732b43ab849d03ce19221e1c6e50dfe02e21dfc5271c720e121dccfcf0346185488043b3880605560aa834a83bf09b42cd84c71de1064e0c981de875f1d1460d43a980d2062a1cfc403106a1c5463b439d866e1e421c3c8390d410df641a8c7886d70c9c239815086a335ec2fc434f897a3c041d884bd1d823c247804305920a42bc5e942ff8012318216ac1251e5d0b460398b3e859b3f3c15042c596862d047148b228547103424c83b900290a8654c840d0ae6134a14fca9907090a1e3188e9c850719d4347871084bb42542b242539b021b2c64086790d8a316c1e38e290d2a28946e889c68497384c1c242219ade2f6a0fdcd2916e907e6263854704da07ba0acc1591e0107be3d5879b05721e72044c3b9011107360e688dc83cb374430a812b05a2003c06b41d393520f1c4ca41cda13a2e340d98abc836342744b041af930a43ac4b241a384ee214c653418f841631da0c1c5270eae42420c0ce931ec905be1cd81d28143149c0508cda8207040c82d41639f6a01da0acc3b102ab0f5c2c98548827f03ac77e413b83de2c6206dc1ef01f63b72039c82f00e5036663d8f21195903366f789528173118c20c40b380163bd204bc52b01b101ee87582450432155c03d400580e62ab40028e632062025a050cdb50cb5025e04b8b4c8137343c5144097812e00141c3809b0142149c7f68b1703ea3942050c0a10736) (q (ReplayFast.packedGroup 6 0x3ffc2e1854b0b2217ec1df85d3015a0fb40778047081a0ed40938a7506ba139c10c8359004a01b47708c5d17aa1b8c21b406d80da2842093c04d18f6149c1038fff0b86152c2c885fb077e02b42e980ef008e35fc166406d844610743808c810caa1ba463e8f2b05a9011e293824b0812366438a848f0aca0864023838d004e01b4334866b0dfe195463e8be918ae2f8a023ca11008e284a077c527040e31ec7ff85c30a9616442fd83bf067a03bc15084e721da03ee289863304b103be29382070a9612741a186c518ba31ec7ff8591015a0fb46cc848f0aca08640778fd913e103be2e983c7083d024e25d84b3011f366463d4081855e0acc3cd86b70f55013659f82d1009a2b7402689690102023c27390ed0a4e1042047c04d0036233c0268081011e024c63d83fd07fe3f542a980fb1c2203bc0f3818116e503ee293841481df41ac56a409381020134047809281b742743d340939faa149c5508f93093a0d0c367866500b2079c2a6818309da364a047cc53011e024c0f38c7703161d4a049cf471faa318c7e489bd07b22772047cf4718a63f24293833d011e079c74f8c770be6127426983431b92123c362856518ba08647ec89bd01de2742047cf4718a63f2402c8c630cba26f44e886e501de0f2c4f18fd520d22772046c2d10036244a026c01b05a20134489808d009a03ea046c0810a4e108c040804d0036023404780931faa036a049c3890125036e47888af071a2242047c08d0102013400d8c531faa2d240478c531f92016432d88bf11561d040778b16811f314c4578b4918c502360408fc9009a006c63d8f471faa0fb41ff83fd011a023c1c4889111d638446568b9908d204fa047c08100363d1c0268fc91faa31ec1f6808d0712023c29380db11e612a46e480ef15422dd206dc52703d6321c24e8aa11f25023e44888b6811b23c4460893719d208643a3811b19dd013604683f10102149c211808f009a036c040808d07123f244bf81b302d606bc09390690dce19540ff4127929e049c4ae41af995a062e26384b7168d05ae4a3812712ad023e026808d011e020463d83fd07fe3d1c29381e7035e384471f8d93085213b41a5800d0935023e00d8081011a036c7a38c7b07fe0ff40d881611c2232b44c4808f1365058600d8378811f41a437586a3203e0912026c08d009a05844d6404d81b60e24046808100363d1c0d890350a4e262c02681e703d21d5c4c889b90afa11a4572404d87121c2c24e8cad137211a48348dd90e3a1b9437380030d1e19540b5808f009905860d984a9198e251206dc08d01023f544d5408d8102023406d816104b60b4429384fb03160e240e081f51d8239dc2f781e7199a11a460141f594160d445bb41c18712314c23581f51999062e1c4818b1542070402c8ccd0cbe118423486550b2e287c84d8b9884b70b44040808d04b507d60f381f51cee2ea212dcfd517f5036e046801b06ed02360408527011a096c06d84230712149c1d083cd1ca222440f381c1070a17dc7358e3f13f10f367e48c7b07fa0ffc29383fb07fa0ffc1c48059079a333432d8cad08d2317451f8eeb153d036e040852701b6108e27390ed0823329c29383851e3e31b465640db8102023412d852701b60e147ea83ff07fa10446708e5081b73f5406d8d9f1b7627fa06dd12501b5096e040808d04b60e2463d81610742224472881e7038217dc71f8b0287f7079c0f581c107f62dfa20ac5490bee3e4a1e6c49d1c220f340d58b7e8743149c24983a103ce3d940e043a18712333423084690b2e2db212dc08118f60ff41ff8fd502c20234293912504b60e84208c1e703d607045be83fb9c2215f21d0c081011a05847ea912500b20f3432e849d0dca32b48248c3084b73f5406d8dbb1619036e5cf8dbd03d610546d086631d9a000c349808f02d502366298f4701b60e840468a7506ba08643a9825b00b1023662983fb1cd60e240468e5087f70e242448e5087433d1c7ea83a0879b1a4466243a181b6314c5dd90ef0cbe19541d081b31d9627ca1d0d0ef0cb6317416a8fd9043229d45b142d594260d7451c40db98a6062c20881b3095202343854081955a02045a64093912223b2040c0810036237a040c081012606cc00d84fb013307843d34093810206cc27d897b0826006c2938093004e3b2c662865103ce31747ec82190aca13bc0e14093813227ba040c0db12f602642098093074229d41ae821901020b547ec8d711b710e8651680271b422e4a1a8c1ab03d6009c6624081941e3f64334865d01010b5664789fc84b7196c62e8fd9141d024e04c897b0826096c237818b01260d7427384e48127149c516838d012608643a486690cba01642448f6b16d9096e209809912f6062c16a835d04b627a216ac9f504b741f477640998132036e1c48ccb12f502664bd8413003602647a3847101b623b204cc41312f602647a38b4f007a1cc412d84e721da115c1ac425b8e62046c01e8fdb161e297c0d582d48133104c4bd852704b611bc7a38ea7043233a45cc8b911b1218342b184ed16f238dc04c837c85ab03c41fa8cf284b725ec2098f4701b62c220ffcecb128903ee00d88a281b742a46de40c59b2a426a053c02700f5001e01380071e5501ee6ca8c7c80372cfc062804f00f6006c0628527014e03ec23a81ff1f923f5412d80db149a) (ReplayFast.packedGroup 6 0x60a077c04701b7013409f8160808f011c003801b118d011e0268c7b008e139c04890ed018a081c63b80fb1d3d031603d80ef030501ee63d803d00f6059a023c161009a0f6c02682070036078400380db157d001e0038047010201341078161014f149c1cf83848103029c0264047809a001c82b820f00360b44023893b0102245448b83ef018a246473b8c771d3e240c24e85d31e1d031622c89031e56007c3728f110cfe37bc45d4081803601340039057008e24ec63d8091010224bc85180a71211020600d804d000e011c04080a7803e3e5a040d05718f6024449d80811e561b9437f80a71af22432053c45911b1020649b90a31215011e026800720ae083c1688081008e3014604838908d2029c6038e7718ee2f4424e8ee2814f41a43738655016a3b6a023c081009a001c10782d1008e39dc63b849d166e3efc590408d816a009c6f040478102013400382d1008e007c7888b370d062962023c04701030134003820f07b60134003905718f60244020801b010223bc621808d07490206026800720ae31ec048801b090a0202048c52709ce423a040d05708e2010463d852703c202040c08091014e0b3408480f9104d029e107884b0a9e216c0b4884f05c221541938b3081232e64824808d816a3be2040c4710a4e428c040849d1f7e2d8a040c20f0a95010663d9057041e149c8648c771d3e423c2fa84e709da134c6cc801f06ae020a003c041011a01041688b35009a001c0368527070a100c1f688351ba2020402082d101220fdc38a8549041217ac58a80a7018a06ac79d40c581e629a2053c9fb143e06ac67b4091803601041bb406d8a4e0e1441a820700d9001e040804105a202440538b35009a0b442938007097a3b0478085d3077a2cdc1e18f2a800f0b444f58b37018a001c5bb40a7814e2cd2048c2d100820204026820718ee12740488c05143a03fc603864317a20a441a140ff83663c9a048c041010201341688d7f0121029e4f58b39014e2cda048c9eb1642001c59b408185a2010400d88db009a020463d80410036149c1a7837681030b440208b3501220b440208081162a31ec201883507da006c29383730e2a15242e981ab01fe11c420e848b0e090246168804d008202b45c240818082006c16888db024e0134020801b05a2024463d8159162a02b458281ab0101056663d8527069d020615481e10e420f6c3ce81f901023c043cf83b105be10342e181ee8123049c1688041009a02b41fb852702b206ac0c5831f01220c7c2388cf88317013463d83ed05a2149c5d98bbb08e2092c79586e50dfe36c20accb8716ea2e2412580ff1bf63c02093c04100360dc2048cc0508d633e2023c01b06e5010609380910082011c00d8dd1030607840c540f3973203cc7214127809a31ec0488527024e38dc0ac41278036024463d8dd1007a059c1bc40918036011c048812703060784020818b91da23940d687a6830731ec2938182824f0244023804d01de05540b040ef98f61024205852709ce423c38a85490bd6049c6cc4091809a00f4020804718f6006c048816703c203bc00f80830ade172c2e184811fbe062c0b58f0503f60cdc2d4819f110a1774311888c833f25040d68b98831712047ef816b066e2b5c42a416b8a4e222469940ef98f600f40b381608123013400d809100f731ec204840b0a4e29d42738715045e3a1c2a490ed054e01ec0f28c7b00f6149c2a385eb01dd01060268041031604fe00f83b280db0efc0ad404180360134023806d027e062c00f852718f60564263835d03c2010404185cb0b8643d42b3823104e20c242d6863f08fe1194441816b1731062e09f806d008e31ec2938161030729d42738167033e0972020c04106ae097209fc01b008e31ec036803d027e059e27390ed06b2172c229415b8a9616847ff413f83c21e9c84e81b3161d01b6026801b18f6102c204806d0e2a02460aa837880db0134023815500da149c63d84070036152474381e7027e049c6cc85eb0b26165484981e102b6060442c809110a1056e0ad84a902ce06ac0c18f3b1469060e0828d811f72282209fc527009a15240708c7b080e011c00d80ef0bd6165409f8485066e07840c181b310ae217442882c317ed060e19b8167035603e462383211789059e5cd810516e905562938c7b0127102400f824b02a901b62938c7b0812102c00d806d0a961c541bc406d98f6101c023801b03ce01b40b3849d01262a140ad87a7030342740d98b7e82b71c2c0d9870b213a056c782416780da149c63d8407008e006c2a481271b3217ac2ca909303c2121462187c30f42059c3f3416b83561e820adca01000e2e7a093c4ed0936056c12e406d809a31ec20380470036149c03d806d0a8e03bc2f58595024e04fe53a84e7045e1f6c876412783c21dfa077cd9909da126c006806080db31ec03d81e70a4e011c00d854901262a1403688ef105101ee067873080db101c24e806d01de3cac372868f165606cc7bf807a81df4494414406d8e163f948924047809a006c0238dc101c2149c1038c7b1ffe170c2a585910bf60efc056806d01de35fc48588a9121218dc45c40ef881a0ed424e833d054229d4273821906b200941a186c518ba3b84455406d81c2152c1f6824b11b2152c24e806d1fca24b2036c4711e19011e0268dc101c20134293820718f6))) (q (q (ReplayFast.packedGroup 6 0x94a1a7d0591e81056e18a815a83d70c540f54321862a26520c6c18d05850c6631c8258800b258c002898c862b01cc599835f0585070684e8af1038228b2186c23b213a0262185c21d207e01cc1c58e991f9a405c83786eb00621c347d98dd90ab612ac24f8f2907563532183c3c713510c160038c00820b0e6c08242f99b12309a17bc02300290b8672a8c84826711e438c8d050c1a0f941f081330bda0b8217ac32b1f190bbe04b812d20f620dc6fe807885c30c2c32042df84f2039a16ac38b07122e8a0a6c0b502990b4601e873101ce02bc24c8d62858f25fc76b895e858b06cc55f42af901a204c157880e8587237c05d82bc8583381c525426f84f609ba15ec0b50eed0ade187807a856b00f43988ea71d7240b409480cb0b890a9e40782a710110ac622a904706b10a9e15e88208283173c0a04227898e0ac203dc2a70b9e01ea0ccc03d1d4e1cc4113812903310ac66db824a8557081c08a8064828317441c240e980fe0fd4074841b1a8635640a0884c85431cb410e872f0d4a1caa148ce1b0bf105ce2538172850f07a40d6825f070e0912141c0192066014a059cf611d31028e05180b284c70f1c3dd402f805e2b7212ec07312cd096e1ea87e284a701cc4d2423f80e6300211ecf3f09e242341a542379b123082118c07309d508be60b8e98844702d4476420980e62e120fac46b03e907fe75189d483f30d945a841f59cde3c8a0f7c645061a18f20f5c0731325079601e8eb9208e34ac3a841d182261d820e5c073166507060f68f528377427447281ad118d05b60d684a702d906c6039899e835f38041f5419f816a335a0c7c55d06b1062e09a8f690f2900be0f684af005d062610e83f8830708042584181898e15220bcc007186905ae19b8ad70fb105a61cc8e0482cf418c30885cb070905860038b2e82b701cc5904107843a08d43de4105800e2d5207dc0071461011e2ee8046818b14a427c408f8a2a1e9c3ec823f0f7901061c1804080f701ec1c24085843a1ef2024c23b009100160af8004809b12cc2dc4047820e1c1a01fc5710aea17ea003c2d1000e2cca01bc7b30f6e1ed2003c007006e011c27390ed0b82149c65384bf097200fc82f860d0312145c6d385891bce40ac2bd403f8a4e139c65390ed097e29d425c8e9d050e18bc3198561009a07440c483e3007d011e01b8527000e12fc2a44037800e00dc25c85271b260e14020c3ff07fa3cb42a44037800e00dc0c78104806f001c0ad800701f6041410590530a4e011c01b81cb039e06ec19c4037808e149c0dd8007020a082c07d801920a6011c01b808500820ce2042c007020a082c82980fb08ca132402384850972023c75a886d05ce285441d4047800e04141059053090a03ec2938465010a011c06284b90992023c7b48846810b001c25c84c9011e058410580370a4e059c2f48fc71e5a43d413e808505563cdc0bc811305dd059e0ac800682c3082c138826302c217a415582ef1946044a0adc52702b60e120b0c20b05e20aac2e88c7a81f7041407d8527000e082c2a5415b880643fa0acc20b1d3d055639f9077207a18b43fe413f8f4e1ec411e87bc824f1fdc3fd861d0ff104160038ca32205040e3ec87cd05661fe207fc7d911c61fe207dc00709960de2079c7d90fee18943fd40ef8ff21fdc31487d8812302443c48deb020604144db40db9b320e12062c047204502c6419882b10620acc41640ad8f561eb43d440a78632449a04ec09d1b0a18fa048c5030f4d020e3ec82c1056221d2040c7bf00db1334355404d8c8a182c6c2404786320c542b34041852a014a00dc01b10ca0b1c43c82b510fd006e18d897310c9001e00383f30a4e0104211804d008231ec1ff85271f62006c107810f0bee15f402382ab008e09c4183871705f1011e17b82f505161c5a00dc161009a001c5db801b0082011c0e681e118f60ff41ff85271f6238441548cad1e022b5c19b842b07a209b415b4041809a31ec020806d041e415c048406d809a01040368c7b0102059c01e8182810331ec20380c480db013463d804109ce43b42e5852706ba006c1038c771d3e056c319875504b1010600d8007123603bc0038aab010201b4003801b00820734026801f000e2edc4f68ecb0ca62d041418b068103006c0368041000e073459189ed004e36745a2406d80da01040b08007003607340f080db009a007c01e8c7b010612042e585c302d60202036c04d18f6001c0aa806c81032b5c19b846510a901b620382c48083001c02680ad01022b9c4eb806d20ae01045758dd1016a292423987c680db0134003808115ce081c74f85c318ee31ec0368ae901e6384c7148ace810301340568007016201046e88081014e03ec7038a7681f7367c36f8c1c816301341038e9f0b8631dc63d806d016203ce6bf82a0816301340368007015a081c63b8c7b0036384c0538027075e1b7c18240a7800e28341298a22800f001c33e804d18f6149c00383fd07fe058400f8e1101620d2a023cc7b1faa149c1038e9f0eae364c276908e800f01341688007008e029c56f905715c611bc10785271a961b9437f867f0d8e3604566801f046e3c4471b8a471bde2b82053c04d008e415c1078c7b01e60246053809081e7011c077c01b01020de2023c2d1000e011c554407b8ba20a9a023c04d008e374403680ef00f6) (ReplayFast.packedGroup 6 0x2e5483a8b78800b007c080816d210200141ad818d15e22e4c4928bbd043a06ac6a8831f03d2090a0c6d08102c2063410e81b11aa6325c0f48bb0836323ec489831f03d222020c6c8ed192e2e120b0cabf18ea2b72002c1e10aa6001411a81610f3105b6080816d06b606345c98c33038224920c6c18d036201240d689271e6a2ffa0d8cb9511da1b5c5c2418d8aa62afc4678af305f6382a0b6c1e1000a1e9a080c369003e37a484081010732056c01780c9043a06b40f48f5101ee0004143410186d202f205cc0b913de3ad41cc8d7f02021aec0e581b11ed22d4422188de820335fc75a83788167040470380b2817306344ec80b91d66283c5178a0702da28b205cc9d9037e02e44558a2f145a0d6c36b8a1a837f08ec021801700c6079c05c83690e4a2a6c83a90fa831b06340df80c1039606c45a880bb039a129c46f81e5816a1dd20e6ca911c0e249a0e5ceb3062106fe042801f06b638ac0d88b5116a6237c36b8b3283630b0446741059c0e04120c6c01700c6079c042836916a62d4483a8b248313220c00d8bc2830b08743a18e09072105e60b38822809306b410e81ed009105be23b90f682db07dc83a4005800a07320b0c0052225056e0028bb6827b001460a4133800a3072082c005150d04060028a5a81f7001448e40e9800a2c8a064c0051689031e0028bf2817b001455540b9800a2882059c00511b9012617e8245000601243504085800a2cfa039c005181d00be0028b8a805712fc1d64005858608c40158161005602f4017839b000a001c05c8b5e805f0214039802b017a0b0c027802f01660b0c027839b000a001c063810502b612a46dd82d51dc5031e1cd8005000e3b9427090a315e902f601580050736001c161802f010a02f407480c7019103a61cd8005000e33b485140c9873600140038ead15f902f6015839b000a001c04282c3005e01cc05e80c7a14a26c205ec39b000a001c4d8839b0586013c0028007002e3ccc37c82d080e700ac0394085873600ac04280fb000900be099802ba0fe00bc1cd82c300560324074402b818e00ac1cd82c3047600140038315017a07ac00b82911a320dbc15a82d0818f00bc06380e905860e6c064d0a512f5031e1cd82c3005608ec0028007062a02f40f580170df23ccc168836e817b00bc04289f51dae2732059c2c300320e6c0028007017a0792015c38b005604f4063802b01660214161839b019206fc08040c9805604f40598085000a0b0c02180c902020a4487d8abf171e11645c8413d816600ac1c58005027a040474c8e510dca079c74786ae827b04f4059802b010a0944161413d816600ac04282c3008643ec76b8abe820300ac4c440c9805602144fe40b3862a2de4015c0850586013c01580c9017227c2015c2c3000a3ad40278085005604f4100894b016608bc2fb8100827b0b0c0028eb5010a0c540c280431dae128a074c08513dd00ae161804f005602161cd8005000e2d540b68085005e03a41c68e991f52338c6ec8e510dca1bac371849d03ce19743518c5d00ae03840b78f6d02f208740fa8e2d023604f412481a51b4a33f45ac4179862a422a0b7c00505123fc42f7816a810b03a40028ca302da01a41cd8005000e08d4042898902db41fc0644161873605e40024105873600140038ada81d303a4082407380e60e6c182800481d32ab401782c3046203a2082c1050009056e1cd8005000e2bd2064c0c9058504ce18a839b02c20012074ced716a10326152800596a60b0c0028365005e0e6c03982c31f96032450d400581d200140178f8705860e6c7e580c9145903a6002802f05860e6c7e580c9025e27f2064c2c3039600bc1b28b3a800b0b0c1188005005e03245a88ef30dca1b1c64440c996c61294161839b1f963eec4f940498d1e05b2002c02f1d5a0012014c3c701d100165a682c3073600144bd802f005201246088f5903ce04cc0b7815b06ca0324516415b80e607fa099ce9b058630440f38519071a0b840fc81ca80930e6c0178029009227ba064ce9b0a32327a024c02f1d361464161838d0092072c1b2911b05c22d42024c38d005e0b0c10483651e3a2e4a015c315141d001600282c3009e00ac00b8f331d1a3a6c031851903ce00bc0c6838d03960d94099905905c22db478a8ab2805f0c54592402b8586013c4a582c303620d944d6838d1e3a0c82002c005047e2d541cd802b00522c2418589ee80570c5416186f9141e00bc0ad8253062a08740248f59005500be01780c9058501261c58315058606241b28f4119ea13fc595402f87360124014802f13de40fc2d382c306ca2bc2017c07304ba00bc2d389d4805f01cc017425d80e6169c55d4049858601241b2815a83130e2c10e81890e721c3435286710dd6091c71681430745094e18a8b7880930b0c12986f9062a0124507821d07160c5474c8f4119ea41bc37584ff0d461cac5d64253862a2dd455c8f8916fd08fe161825306ca26c41cd8005064200a44a2903f047d094e00283150736094c0398987132600a41858948847f0c2c4c54005858600144bd80170d2d07ae1638320800b0b0c027800512f6005c1b280631d1a079c0f5823f13ee0e3478e8b6a847f0c5459741eb862a0d3c6758f40800b001474681b0800b00140ad823f0586005c03181e700e635a45544005800a07ac12e81f71ad2)) (q (ReplayFast.packedGroup 6 0x249a116c22d164a047c042836716a22d541ad83691666383c46f422d847e125c19e8007047e3a34116824996a62d5458b82a1161108b619e840f07aa001c11f8e8d00d2083479b8b55046a2c2446f80bb043a08b2122c01711bd08de64e823684871554789423f806625ea11bc4a520b9042e1fa851b0732042c37080010d0a3132118c6ad1dfe1bf2117cc591c5908b605a83c7101507ae7a4833f0da507a62e18fe2839b304c59241cb99360daa0dbc0871b3237b20b9c00717b904868328b52806700cc09040ef89f606dc0f08768806708bc01940cd9866383c5ff40339b2202140668b2501de072c5c281cb01de00cc62f8b0d010a34540b941cb82e6336c32d86d1067a001c0428b330066317c1d48d0b1a2a30ba0b9c17301de336c32d86d1039600cc6858d8907522e3a0e5cd8917f105ce19e800705f103be0b98cdb0cb631743a18b3280a301443fd831b0e9a330c07741b7836e0b120d8ce711fd9064608f8b54831b0cf41ea800700d208d41318b4c82e70cf40038b54826b0b6c41b8112824b0c9c18f85e28243364446f411f810a001c071c369058503361b488de8143097c0fb81b302e501be05a83271a6d01ae0848d18800f2c94071800700d637447ea8e070dbe2a2a035c00700d61d1436f8c2080d701a407185271f623da409a804301761d9a003c0e3000e149c0358dd100de03ac06680a0818f118476740a19ba2336c32d865f0cc2316c33b8c810142248406388be814302846c4811f000d033602a8aa1196e04440c6406f81c601ac6e8806f019a17e449088bf023a34c2066cdd1135207ac4ac8441136501be7ea80e280d7038c003806b019a0484037411f86c62fe2037c52712462484092846701f20fbc037811e82430d8c59940cd80d6038c2938fb1019a048449190b9117d048607185271f6207a45fd90b91505033646f80e303ea07a44cf406b81c601ac066803318be08da066c033019a248c11f8920819b00cc29380cd1d6a3e9c68c8385019203841f684611fee30845c79107177103364d583071c1a26a2035c0330726149c0348fb11ed201ac0758dd280d701a42938fb11ed238d4334867f019a07d41c288bf07da01aa066c0cd1355047e1e386c50dfa350c307842081c72c945a980e3023e2d4464486cf0cb22c72071c085023e038c27d812102a70d845994121887e154c1c980b5163a3344329865102421b1c62e86d106860d041db8eef1e26127c0c840e3823e1d145a7407f816a04947c58ddf02a501ae03f80e3023a01aa08fc8df164a047c0d88b5301ea372c74541b18462104a08fcb53010a25ec08f8f3703ce34641b68b4d01c20e9c2308e29045a3fdc0d8837f1e9e1ca208fc11f00d225ec68c836d1e66043c35d81351ed2072c5358b91172637bc34086c919122e520e5c1cd08c20e9a08fc36d0d760e9c4bd80691d1a346487881cb21a2221c2188b17036a04d47b4884910820acc15c8845023e20fa014c4af005108fe1e38e0c8463237c117c363010908268938882836b06d4154838483ff149c22683848347149c0d18159077106061d8818083f3001c65685ef08fa0d1c21e41f18a4e07c41c241f58a4e0e1468c81f1884e03220f5cd0d000d068e88081a31d3907a61b1800683033c240c083d680df0e5c62e86fb07be01ba0edc4830191073611d879308fa1cd41ce405b81fa016a08bc11705021e0a0e0d089039506fe1108772836317842ec813c834f3a3400f806100c6080c08a8c71034e06b67808367099d016e652805a834f423470a412383c613f2018c51b043a0e6418f81f1034e1cac7ae86a10d3e04940918cc118ba1c2429d907103b631cc812855b093e00c42d8871b09c506361de891e831708d440541798b3209b42cd8f0082db12bc64541618e2a34ea09ed0ab1785042e72786691cd1041e021830c820b0e0c847410184e63ff207dc4091e1503a6303800681930e9c003404d809a152a063c3c70d2902e61cc851b07020d12059c60502f1019e4bd8003016602e404280c7155a019c58440c786ce072a05ed0db16a502e604286bb031502ce001804986da0212002c3090875000e00189ef16a23a3405980051eb2007405e80b902163d5c6e281e7009102e674680c6809302e40248d53124d031e0638ed111bd012610e80491a0e23ea063c71f11d902f64838b79175635440db821d063e3ada05cd075172902ce0028f591d1a021479b8ca306c6079c0598b9317fa03245de40b382022c9463a907517fd01260f8872b2026413a002cf59000a02cc05c835b0092087405e8d510cde1a8c0638bbd21a603260d38c32818f3d645da90d30e56303205ecf5911fe246486981a7127902e607d872102160412059c553016608ec08340b3800a02cc746835b11da383c5c240b3805e00146b5810b016501267468b0e800b0d7c7ac800506d2056c06381a721a604f2002ce8d1611000e4f780b900062d440028379017a0124033d0c711bd0126024839911da06cc793886b1722047423b8e9b00ce29aa05ec8cf157e42743334049817a032402490c7124d03265bc8d9f11d902f657988cf15a2341c55f4003817205b40018f3706c6079c5a8839902c22c2410e81ad050a2cca001c0050192005c840815b073200bc05e80e9043a06b40f48f5b1ea21a84001868f18d105b605c903a8203) (ReplayFast.packedGroup 6 0x3e5c004807500ee14a4293808906c23aa41ac844f074d022604280031f2e002403b803f00ea3c640848f7300163e9c1c18089074e113c1ea837507760582044c08900063e5c00480750016083c1d38551089e17d485f8c648113000c2938f970012058c1398075041e328c2a087171a1a32a4178403f810a00fc7b88089162d02567648548811b058c01c81370889022610783a70a9a17c4241403f870a00fc0468bb8807f000c1c28089011a028c1f68ca301360d841d3846101722dd438a85490ba600fc30d8d0d0c6a04f42068095072a02f409580cf00c2002403b81631a5e324205ec07500f2065c0078025205208cc06b81dd01c2145c26c8f5f0da60d4c5d8403f80060e9c1b080a31946120c2fd803f089a162403c8197113208cc0ee851681730e9c103854b0a9a144c18c85a08137000c1c280890146026c05c82071c3204041ba80090a960b2c20c87308173000c0468b15007a0ac439840a38006340468c8eb5006a344c14880cf05bd026e1a68374812b24045d78073159502360018f191f2e0424004840d1e9a01d2044c003070a03240448f191f2e0424004840d03fe01d2044c003019203a41c28089081a10fc68681ff201604f419b80750ac6403c28680f28113000c0748ca318e235ec5dd80bb0112152438a81e103f63e7c47e8e2911f1022605d86b718e22f2406480e901120dd424185eb0c621bcc2bd408986c21cc40f08483169618d431c829c80e703e41e38d790e02195433b806680d3149c107820d0d6e16642a44067835602d471e806a8093427c3ae4005800a3482019c22b18c201e474280390256437a018c407025a042468883848007000c4f74007800e2e3c001809a804f04045a581290906072426b401781ea25aa003c921002e001c01380350062006411d8553006500c600189f100e6012401880350a6608ec2a98d13205a08cc0d0836906c6030459a907509ba41cc3f8403180622bc46fc8be2802f2484003806716ba021401380350476154c6898f95205a09e411981a106c601a400b87af20c22d6a00bc23b0aa600d481683691a0202241c2808d1f9e151c1d387f9002e11341e982110c320b343f182ad0ff6030c06a858109061f3430d8302811b154c11d80891a2600d48168233034209cc7ca87f50f4e15243f9826709fe40143e240899a2600d4816823303423e542a187f50f4e1fcc27f8b5a80d3344c0cd8035205a340400c8ca3050600543d8820b00d20e142a180a30196263c3c4406981a60222033c08d0109005e01a80170067344c7ca902d00a6163c119403186d204ca003c00711c20904013855300e63e54689836d06c62d6c82687a51669009e00189f0800f000c49089f100e600d411d855306da34046898007004e00640298363209a2d6c59a84dd04d21f5a013c1e71e6e433a003c5531f29000e0138b4d010a064411f800306da01a40198191017608fc05c80950476019c7ac821d000e000c27d811f046a2c9401888fb016a1db204ac095161102e61b38002812b08fc08f803300d23a340338b54811b0db4490407f803a38aa003c08d00fe057c019806900ce2d540468b53047e07c43908006811b009c5a6407f80fe0c0411f400380d2000a03fc07f15e6009c5768fd5012901fe0198969011a2bcc05c801f017a42045778abf012a2b240f881f50a4e0c7c0fc8fb1119e067c03f8a94817b009c57640b9800e0256013803300d22bb40338af4811b009c019806915da2bcc0338d7f000e2bd2035c0b50129009e08f8b55047e103c03580c3011a009c68c90f10229009e035810b004e103c11f806b018602343ae82210ce6249a013c40f047e01ac061808d010a1d7408e83990aa6009c03482ab0bf2370410380b90a320e9c23080bd02d2393c33440bd9d5e241a05cc54b0a9a0b9c12a82590472065428981e2811b2c2403583f5023a38b4334867f197901ae0358b09011a009c11f840f1d6a35fc05d83d5019a02e446780bd15a1033620783d5017622fc53c80bd816a0f1c3b940b9811a08fc2078d7f07aa3ad4103802718a22c5c04f80b90f82241a05cc0b5004e08fc1038c51013e3ad405d85ba813f3cc4132828b04b102360358027047e103c04f808d15e62e546288b1704be02e488f80bb0ede05e41ea81be8173009c579808506c60da41b68bff17b63594619408d8732009c11f808501722afc6288b170bc202341b1836906da2b7456881eb15e102360138085081e233c05d808d016a2bbc3bc8d0d0bf902e6584851b047e314458b80b904622d3a05cc085047e03e42a9840f034e34340fb85e11d4a097c5ef86bd1a8d027e0358027047e02142078a4b14d62a443ae8a79078e3e8c05c86cd07de3354546816d1a1a2a52035ca5d013e009c03580bd155901ae04f823b0aa608fc124806b11bd027e10e823b0aa6009c11f840f00d2027c0668a5d046a237c0358b17031a097c59281df0f710336863809f955a009e116823f081e009c8888d18804f027c20783d5000e08b411f8e8d00d202ec066802714f229ac45f83c7016a08740c54027819a08fc746811d02e600040138c4d045e23b20b9c0cd0732357a066c09f000e08b40b9892903722a4a04fc11f010a08fc1168ca306ce3a341ad8369019a027c0858a8f150606145354253880a3582128c5790a623dc2066cc39019a)))) (q (q (ReplayFast.packedGroup 6 0x3a41d380230282034c094800d0016024c2418fb11fe63eac2948ce705a60d1c028c375201e0d62006c40b1b59002e00183a70282034c00584830382046c045802308c203a4027800d06b605a402e90e500a1017600180d30282022c011800d06b638041d3800b090605a402780bb020203a47d88ce70382059c46f80b503360174151898d134626940ad815f20a101764d68c951361014646f805100ba3fd41518e0f0911014646f86610d160532006c003009e034c1d381410016120c05d808b004604040748fb119ce10040e0813d0252046c23088df06ea403c1ac80ab1bea43f4070800d040206f42a882590636021c05a82a7175e2eec0288bc2810f127405a81d5029d0036001804f03320bda005c00301a6022c01183a701d204040278bf500160dd48078ea7001a0e1406784551b820d64165854b0a92093431a8090801b000c027808b0046002c1ba900f17ea04f40698129028203a4080838319ce0d6405583e7065637d42b9800d023201341368003009e02ec46f80b5055d009e6158e2917b1003600180d302820e9c10080268017000c5fa808b004603a4080835b09ee002c1a3800d006204646fa8383030100360018bf501a604a40a080e9011604040098087205e0f5c19d832b04fa168c04d809c8017034c0a0835b1c0203ec006800b0215003600180d30282022c011835b1c0203ec074810109ee00c45fa83a701ae0d2c08c8009001a37d403b902f0706102c74385490136093c31a809c81af03ec11340d38006050403a800f00123864069813d112a035a069c0d300061cc40458023009e0dd40d88faa81a7000c045802300ea00e404980a389060e9a049c00301d2013c0b081bd0449022e0018229025601e2011c00306c20d9c0b2809300ea04a40a083a701d20404027827d038a1b0c051802309060cac05d827e80473ec4294852b018a008c0ae8015010e06dc38a808a8147000c04980750252040413e81c50d8605041d38df7040e0bd42414093800600e4080827d038a1b0c09e800f074e028c0a084830656095c03880df0706102c20487150a92174c06b80e107da3e340f384610126375c0018039020209f40e28b4d0147000c361813d001e05041b081af074e04047d884011cf2031406f842f00e203ec12b8f031a79024e0048e1912f501a62c686448053034c01483690eba0d9c46f80bb03c2028c84e8f9e805334340348b4d01a62c94049802916ad024e0638a908053024c0148aac8147010c05d8b93044603ba040c0b50ee101a600180d31a1a01340dc82ad022a028c19b81b500c20194040800900d1034e86680d3000503e667f800281a7034c88840c7818e0e9a049c5d914f2292c23980f9095e086a034c069012609920dcc00305de0134156811500c20194004854500ea06ae7a68384834f1cdc00141a381a6000a0d0c003009e376a08ec003080e0e14096845b08be047423d83132001050e4028817028620420cfc0031c360b0a0c6c0b50ed50506042818d000606448078003025a01e411581910072101c007810501a6337c06f803d009e237c1c281411a1a01ec2af861305ba0b641f48cb30ae6094465585a9110602d40cd8e5d1679066e4d389b912de2d9c4dd418d831a06467ed8002831b000c203812d001e00e406f8105038a3fbc09e418b8406175a0c2cf8f0a91060e1b188de82ff37fc6ba40518c0a01420bcc56f1c8905ce0b5837482db3434080822b074e01e47bd845109e905ae1d3835b02022fd41158c6100f200243778f7b1d920d2a0b4c183085a32aa0b0c1010be208147b5832f044a05fc29581e30532353a0afc6050646222c127887082b73ec41e78e710215035623e85ef01a9031629380c48293374483c413d80f604ac1878078826707a47c7401b80ca10c400d413180ae25e4513411f9f1e010208ec3830abe094c22f410b844e0d2a084c27b0072058a082c1311ff503567bb81e700b232c432f83830d9236ac2a440d3825a20dc83d82b700f102263098131011103366a48c830291030e82981a318ed02f602180ba812709cc0b14031810a007c0018d7f009a0ab4651836700c20da41ed81e106b602f478080cd1bee00c40bc80c301760e9c2a484830a4e024c11e8079104a020431d84fd172606ec7cf8924819b007c03080bd1e02013415683a7085e0452061c545086606041c240bd87b6150c1c2801f00c20e9c213804d055a092c08a404d807e007c7cb815b007e0da4651804c8127000c6868bf5003e01846bf80b9032e01d4814800f022a037c1c18092817309e403880e702c6032c0cd801481330c5c893404d86ce35fc04c403f807e14ac2e18549007e14ac00180bd009a056c1c285cb0816170c65180971f9e0e9c2a6850f0a12081c2b180b9090600ec31f90f9011901362958577041e17a42a78ca3009a3f3a05ec03f0aea15bc2bb8dae807f021401f80030f9e37dc5fa80bd040e013c0748dc1074e040470c86bb086200242a8807501ce0b2c19a80af065209642898374817b00fc3e78bf502d502562938c7b179204147c7809481730b7c03b409983f60262051c00305de0aaa01fc03f162d026e748861901130c5c03c403f8006021401f85290a4e0e0c78c8f970212002c004807700ea022407380af04f240241ac809b2212058204dcfa706e9022601f8003010a) (q (ReplayFast.packedGroup 6 0x7340084023802203940bf401b800600f43988ea701ce008c0578328802325ec042801b004e004400580251859006e0018e8d00160e9c018803f1b82386410380250035009e0018085001610fc4bd8e8d004e0e9c018803f1b823864103801b855a002408a81b5013e01d45fa83350035009e0088b5280470b2c6738185006500860018f4702d9007e0018101001608ac63080790072193a008c97b010a007c0018e8d0a660404005804f074e00940118b171d6601241018021001201dc630807501ce00cc00880af0652009c0168af10182048a016c003074e002c0128e8d00462c5c75980490406008400480e700ea02bc03b8c6100660ca40138011009e02ec46f84fb0906186c197802d016a207c09c880c805b000c135895b0ade012a013c003009e18ec1ba851504b1009635d80288047000c00582ad036a013c1d380bb1d1a14cc46f8023067a009c0168021022a0024032807718c201d4126824f002209941ba8483016a00cc0288635004a01b440a40518006145c26a83c50097026c31f4033a012125414f402d800614cc156804f074e02ec74688df17ea2bdc2ed802d086204cc17f8060805b02d44104027800614cc011833d00160ab40da83a71d1a040401e83611e8e1cc475380e70182416400880af065209948048ce7070a2a64212887a8047008c74680ec80470ab41d38e8d001604542178427070a008c568401f803e0212011c0031d1a05ac0d640218016062c031401f8016007c3ae8b250006013c46f800b074e118400f80b500523a340808c7f02e21b2c367868b0cb20084758820301c2018c0048075023600440a7831b04b206940f1804b06c200b459940219632031c52a401f803e3acc0108b250006013c3d188de8043000c35d8bf5009e02ec46f836702d62db45b18b6b016a02ca00fc3a71d1a14cc27d801f17ea1aec01180210e42109c21781ad0709008600186bb009e237c0d984a709f63a34299810100160dd406087310022078c42f401f8006013c46f84a709f602ec746853300161d7406081e4802309d46f8400d8c32172402f400b810a002c5a9800d17ea2d3400180110282013c46f801f12f631447468b17169e1ab4382869301422ab200fc0030022013c46f801f005a00340a08e7f0cb6197c36886551fc231f40108c2f00662bba010c0030da2013c46f838f1efa3c4c28c8b5509b203e2008cb5100060034009808b02020044115832b181500461b38b25025e25ec001800d0282004c0458101009e314474680bb002209f200fc00d0282007c0a98bf517fa308c1ad8026803f00345fa814100e2014400f802117f20fbc5fd402180060504006807100a2007c1bd851b17ea00f41ad8ea7004208641ac8b4f09b20fbc2ac873317a901c60018f47166501465fa8050803f154c00f4051984e30bc600835b1c522f7200fc00302822d3c00f803d1665007e00180770432146c0068bf5072a007c5fc802120820d6200fc0030a3604040288c511d1a2c5c00f85e1046e2c92028c00300ee086403a811b072a191c223851109b20f7432d83591cfe267a00fc00300ea1c8400f80cf0196005470b8384806f207440384ff1035009605882c9059e0afc43940218026002c0a083e706aa15cc2bc802101b5004619881d704fd00360a0800d0046028c001822b00260404045827d043e225c03c800b03820e9c10b8f7b0a120042011c0031e8e013c0b980a28043000c01e8d5d06b100360108141001a11b424187e8801b000c010800d06ce022c0a086170016013c46f81c106c2008c4d78e5d17fd008e0118fc3135604bc5eb4023936204bc5ee4021801a0d9c0058bdf187600940e0812f1365004e0018039025201d2006c003009e00343988075001e00241d38013004a18041ba842f0695004e001800b001a01d40078013074e05047d8848280270e0c2488fa501bd00360018141011604a40098023004a3ec41d3803708620034001804f0176324c0808ce70c2e237c0de8127016a30dc40f88070a022072006c0031f6205040058101009e00846ae800c806f000c7d881410016040402790e30f0e00840068e7307cd008e00180130252002c02780bb004600947d880511f62002c01b81790b5101460018009201e133c1a54037800607040058077034e09341278217053a0ba47cc40258282028a011c003009e004c09481410202070c03880a30006013c08080bb0116050430b800b11be3ec40e083a719ce069c0bc85a90046043419690e30a6215e41f3835901e6000c02780bb11be02d40cd81210ed5008e0018fb102f216a4267813d026609b40c4829309fa0634434910b1301004e0018141074e120c2178013001e39e409e8003009e04040a08129113a008c1d38483085e004c038802506920184216835b1f06022c30b88df04fa0cb40fe82551106095c0f380b5034a066c6c5804a8027000c0278101028204a444e8023074e120c7d883490016004c0688ebb0029004e00181290116002c02781010282227401183a70906069c03b8401085e0d241a3842d06b613dc7c1861701ba004c028800300c2040404382092096061c12780370576219a043c003009e237c5e180f700bb02d40d040519f060cb40fe888305e60a3427e8c368047000c006889309e60142006c0031f620dd46738ff88017000c0458101009e) (ReplayFast.packedGroup 6 0x163bb80b5000702146f98003006a028402886bb17ea026464c80d301e62d5a001c035014201440018015000a031c029800b0032006a002c3a708ee00d40258003002a002c00d8005003201a406e400b800601cc3d84005806a028400180150036004c00c80a88007001400182ad00850016002805f0022186c04280030bee1aec1d380230016149c63d8e9f1d1219f48618563023e029484e80ac8017001403a80850d76017c008861b000617dc016804101de003c03d80c100ba0394005801d027d01ee016861b0d76008c441808f022e02fc15e4075810a186c35d8023000617dc13980b3004a09bc44185ab1f55010604286bb0c36000c2fb804080bf186c04280030bee37cc02886bb0306023404a802501c90106020802501190016002800d803e0212002c08501aa2d5a001c08500f6038c040800d08ee3f5404b816f0126000c088809f023a039c06880051f6d003600680db00e21f62020c0e3013e037420080f8801b020403d847d008218f40f7800d1d3e036402f404180f601d404080e3015611f406c8041070a0274295807e8157037c02f858b03b10276020889b086901d60018bf500ea036c3ec40818d762fd403880db013a37cc05e8080813b0134071809f00c202d405e80c88127038c23b8bc102de16340558110811b038c011809f1106012486181170b5d01fe13882971af901ee04283a7011a109463d84310be617bc1c28d9b0a8a01fc635827304e201ec803800a811b11dc042407f8076000c2f78c770a9617cc243843101c603dc016809f200e037201dc3a70109000e0428bf506c200ec1d3847701d6000c2f98425085a3e3c6cd85450a2e009c07c800f18c9000e33e847700e2000c4418bc301ee040a01dc07f010a0d8433e889909f200ec024407f8a52021407d838480c30124025824500c2018c05c806918f6033c06e406d818201b202ec0c10209010e026897a807b001c6134015810a00546f98021817a0af200fc0e31649007616b90d6802b005400e8035048a012c0318e2b00d21aec06e401d802a038c00e910f00fe433401e809d0126028435d8137074e02bc046855d0211005600a80430052038400ec1070021005600f80e3013e012402590cd19423d3c00e8115017a033c0658385002a05ec2ae817700422d4200fcca1003a00d402580690142060c866805d1a1a04dc065801502f606740bb80531ef20a6c00f405d9e9e43340868114808701cc02e8063048a010c00840e1806a091402580a100c2018c03490108193004418f877080874274021879681530324029407383ce02a40428ca1002201cc0f68aac80e702a40f38063048a00440328ca101c62ad459684c1021e2d74014807316c902a64bd80a903e60042054c0871ece25ea052c17d0a16010a046c427070901a613a80a9014a358c029817501c1004e009809104f9001623b80e3011a17bc0028068822f09cc138807680a300d40244031818e00c2021c04300a1014e02988de8193073c46f40198032237a01ac03511bd025604a80c881d303a408c410d8346028a066c0fd0199042e098801080f301e40b340f781ee06d2029c03500a5042601e8358820b0a4c0364089874e0d8404e8093007a113c0c781ab012501e61298088809f112c228859d009d00a60d18028805f00bc03c410181c60212017c0e3005d03ee1c18c6d030a0e9a07ccc7b01dd01d6060829700e9023623e8e5b0bde33ea001c6090005002e005808d000502e600580b9000503de09e800281130224001400580160012077c00b02c6000a04ac095000503b60058149000503ae0d7800281d304d400140e79dee000a072c00b1a410386005819281bf002c20b40dd81ce000a06dc00b15ad035e00581c681a7002c63340d1a0da000a063c00b1a5d030687c80028177002c86740b3832e000a058c00b173102ae22d8002814f002c84540a1a05a000a04fd00f0005027675380028137002c17140938e62000a048cbc90005022e3938002807700ec001408780162e5203cc00b16f101de005823280eb002c199407180160cda036c00b0671017e005821080bb002c109402f801600ba01ac0350005014600581e0809f01e4001404b80ea000a024c0770005011e0968002807b00f4001403f80162e3a01cca95185244ac4d9403780160cdc39a81168063000c005803080670a6c360403182ae2a240b1402d8006002c0844027800600ec0ca8076804b002c13982770671008e00180a7013201e2010c0b5006d007e27e8b508037002c10a40119612002e00d800b0022015420781130045006e001804f11be02d4001804f0176004400580eb1006000c00d8085003e0e9c5a680210d7603a45fa816700220154005843102223fcc64981268037000c00f8085169a1aec00d8bf5004203a402788df186e300c7078c3c8047000c008800b01d6013c02e88de8037000c0428101003e0e9c074800b06c2006a010c003010a00840828e410d7634340018085003e0e9c23081010022002c52e8b57169a071413e83f5008e1b0c58b4021810a0d84008800b14ba3bec32d86d10df6000c042801f074e1184074800b009e237c52e8b55169e2ccc01183950486052a00fc085004a009c5aa835b06ce008400f4027804a0d6c599800b14ba000c02788df00220d9c07280570cb61b447f08b50804b))) (q (q (ReplayFast.packedGroup 5 0x3c6f9801d003201440398023005a1e243f1800301ea074a016c003000200d4025831b023200a606780cb0f62024400c803500960144176817b00a600cc2ce863e804700d405080ef018e163c029401d8006006401a804b0226285406e806900e61df2007c003006a00a40c881d080030014058831f001e00140168c3100aa000401a804b0322046c001800500710006002801d0162008c73f865f0cee195407e831d063e0c941e380b5000201ac1208e3c800300140588e7f0cbe19dc32a80fd078e32bc05a806700d62534000807d0b0e011413081a90d4d00b600e85b7004700140018b60803b00140718bde801f00244bd400b9be60182004c04d0029001630d800b00e600140f38e9f0022008c4da8010800b002c00481e7000a32844bd400980120044007801c8013002c04280050ba6038c01a804b02360024017802508e603f41b586890dfe10741f680350142006402881e700e6366c63d8030804b000c5934009801200760018b4c8013174c23980fd1f5a03f464083c708410016001800b000a02ec00480350096046c008801d01fa072c02b401d800a25ea004c003000a0214008800b0c3601cc01681e7001203b401b85f500820044042800b00e6170c30d802d01c6022488780430a8200740798c6b022e023a00ec02500ba007406285168087002c0f38f7121d10106293837d0ac6123c63b40098006002c039861b03b6000c0058005017611cc008832703ce186c00480238182009402e8077027d0026001861b09061f4a002c003001601cc2e181e70c36018c032804d0012001417582ad0092171c041401d852e01b2005c0030f62021430d80410016013c011801d0086170c2fd858901e5010e04280230c36007407f40238006021430d80a28017000c020861b0016008c241805f00861f4a02fc00308d9010e30d80da8047067c001861b006e0042005c0410f62010c30d805f0016008a02fc0430c36008c001808b142a000c04280e307aa1e0c3c28327014d010e001808501c60f5430d804305da0ba402f8483011628543b287830f1e14b4312878a80bf000c04280e30c36017c053832702aa1e0c3e98a6d028e1dc202fc003010a038c1ea87e50fa2189c3f040438006186c021848300be1f7c3ee861f0fa5017e02f87ff0c561fba02fc6210c4e1fb2021c0030016022c50a878f0f0618843c640418f62021430d807100da0b9414b802d0082010a027c20f0029010e001861b090611b43f540418006186c04287b1005a01b414b807105ca026c045828f00522852016c023003b01e402783a6801f11cc037400b800603a2002c2e700e1000e00280bd0005) (ReplayFast.packedGroup 4 0x212000c00102a1000e001803e8037000c08c401782022f5a009c001048d00460808ad0801f0404012400b8006197436380590686079c09d849d1e0d00060008084801300d405080130045001e0018c24800b00145ab400180060024003800101c60c6c1ea80bd002211ec05a897b01ea002c0a18801008e044a005c003003e00244bd80071cba002c1e3800e8023000c00380e307aa007c005800912f6004400b80a71ade07cc02c865f0caa02d47ce83c70006003a00bc0b5017a2062008c01f0016001c000801700220c7c0088e7f0cbe19dc32a80fd078e16dc0338bbb00562bba00bc00b000e000c72e800f86c22fe2005c01f16a20024003800b0dbe000c4be400b800e03d405a810a8013004418f8008800f00d4007800700160052003c003001e00d4025811b0002038c00d85331be60e9c0c18461003a009c0e980a7063e005c0168dc9093a0f1c0038c271d1217c45dc402d80060014053831d004a352432d86fb17ae2f3c1f780cd1efa0f041e4838f0b66112409285210eb1005e00180a703a6263c65d900d028a03f42f88dbb005a056400b40278006038c12d401d8006038c1ea87e30006079c00d81831be6003c01a80e3014e09043d39103004e030c077401b80e6007400d87b0805b000c0e9805b0079007600180e307aa)) (q (ReplayFast.packedGroup 3 0xbc00780170022119c00085bc801f003c001c033002a007400180570cc61a8c0094003800601cc0018015003e1922003c021004a001a006c00300e5001e001801500662d4400680071522021c07880570cc61a8c0398012801b000c03980151a82003200ec0150006048200ac97b00170054001c02b000a0084012801d00c225ec00580390005002e01a803b08c200dc005400199360002005c005006a00f401d846100161a2407a8000807b003c01cc0350076118401bc0fd000202dc3444035823600c2019c219005900c6015804a805b0084028402b804200d2013c01d000900966f98084803f040406b401d9a1a) (ReplayFast.packedGroup 1 0xb4005800700620014010801500020064006800301520a5401180f50f1200a400d4003805a001c01080088003000407a8014800300d400a80270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24319 : (runProg 6 (evenMask 217) (s24319,get4 s24319 0) p24319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h44 h56 h72 h74 h80 h85 h102 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have good : Claims4 f s24319 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4912,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1134,Z7114,Z1134,Z1134⟩,⟨(R u101 Z2311 101),(R (R Z7780 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3210⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z5694 u56 56) u120 120),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1396 27),Z7360,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2483 u80 80) u108 108),Z3445⟩,⟨⟨(R u10 Z688 10),Z6837,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1565 27),(R (R Z7567 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2656,Z3745⟩,⟨⟨Z930,(R (R Z6968 u21 21) u85 85),Z930,Z930⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7649,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z2952 57),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5052 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u21 21),(R (R Z7145 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2355 u38 38),(R (R Z7818 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3268⟩,⟨⟨(R u27 Z531 27),Z6719,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7395,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2548,Z3546⟩,⟨⟨(R u16 Z729 16),(R (R Z6863 u44 44) u108 108),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1621,(R (R Z7588 u21 21) u85 85),Z1621,Z1621⟩,(R u37 Z2712 37),Z3799⟩,⟨⟨(R u91 Z980 91),Z7003,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7679,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z3076 u44 44) u59 59),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,(R (R Z7307 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2386,Z7834,Z2386,Z2386⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6774,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1511,Z7506,Z1511,Z1511⟩,Z2581,Z3619⟩,⟨⟨(R u16 Z784 16),Z6880,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R Z7606 u21 21) u85 85),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38)⟩,Z2784,Z3837⟩,⟨⟨Z1019,Z7056,Z1019,Z1019⟩,⟨(R u10 Z2124 10),(R (R Z7716 u44 44) u108 108),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z3132 121),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5408 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1329 u25 25),(R (R Z7329 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2435,Z3376⟩,⟨⟨Z671,(R (R Z6812 u21 21) u85 85),Z671,Z671⟩,⟨Z1539,Z7534,Z1539,Z1539⟩,(R Z2616 u59 59),Z3670⟩,⟨⟨Z887,Z6947,Z887,Z887⟩,⟨(R u100 Z1850 100),(R (R Z7622 u21 21) u85 85),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2850,Z3883⟩,⟨⟨Z1038,Z7092,Z1038,Z1038⟩,⟨Z2207,Z7754,Z2207,Z2207⟩,Z3178,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4962 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z7124,Z1138,Z1138⟩,⟨(R u101 Z2320 101),Z7786,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3234 u59 59)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5748 u56 56) u120 120),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1403 27),Z7375,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2487 u80 80) u108 108),Z3470⟩,⟨⟨Z705,Z6842,Z705,Z705⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u100 Z2676 100),Z3750⟩,⟨⟨Z935,(R (R Z6975 u44 44) u108 108),Z935,Z935⟩,⟨(R u37 Z1960 37),Z7655,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2973 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5084 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1182,(R (R Z7152 u44 44) u108 108),Z1182,Z1182⟩,⟨Z2361,(R (R Z7822 u44 44) u108 108),Z2361,Z2361⟩,Z3277⟩,⟨⟨(R u91 Z550 91),Z6738,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7492 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2557,Z3564⟩,⟨⟨Z761,(R (R Z6867 u44 44) u108 108),Z761,Z761⟩,⟨Z1628,(R (R Z7592 u21 21) u85 85),Z1628,Z1628⟩,(R u101 Z2732 101),Z3813⟩,⟨⟨Z995,(R (R Z7016 u44 44) u108 108),Z995,Z995⟩,⟨(R u57 Z2067 57),Z7688,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5301,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7312,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2406,Z7840,Z2406,Z2406⟩,Z3322⟩,⟨⟨(R Z643 u5 5),Z6794,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1516,(R (R Z7515 u44 44) u108 108),Z1516,Z1516⟩,Z2585,Z3635⟩,⟨⟨(R u16 Z796 16),Z6892,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u100 Z1753 100),(R (R Z7610 u21 21) u85 85),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2800 u102 102) u120 120),Z3854⟩,⟨⟨Z1026,(R (R Z7061 u44 44) u108 108),Z1026,Z1026⟩,⟨(R u10 Z2136 10),Z7722,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z3142 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5441,Z300,Z300⟩,⟨(R (R Z1356 u74 74) u89 89),Z7334,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2443,Z3384⟩,⟨⟨(R u16 Z675 16),(R (R Z6816 u21 21) u85 85),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1544,Z7541,Z1544,Z1544⟩,Z2627,Z3692⟩,⟨⟨Z901,(R (R Z6952 u44 44) u108 108),Z901,Z901⟩,⟨(R u100 Z1857 100),(R (R Z7627 u21 21) u85 85),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1106,(R (R Z7097 u21 21) u85 85),Z1106,Z1106⟩,⟨(R (R Z2220 u108 108) u123 123),Z7759,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3193,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5003,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u85 85),Z7131,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2335,(R (R Z7798 u44 44) u108 108),Z2335,Z2335⟩,(R Z3258 u123 123)⟩,⟨⟨(R u10 Z478 10),Z5852,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1424 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2519 121),Z3491⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6846,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z7576 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3775⟩,⟨⟨(R u27 Z954 27),Z6988,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),(R (R Z7668 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2977 121),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5125,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u85 85),(R (R Z7156 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2371,(R (R Z7826 u44 44) u108 108),Z2371,Z2371⟩,Z3293⟩,⟨⟨Z565,Z6745,Z565,Z565⟩,⟨Z1502,(R (R Z7496 u21 21) u85 85),Z1502,Z1502⟩,Z2563,Z3579⟩,⟨⟨Z770,Z6871,Z770,Z770⟩,⟨Z1650,(R (R Z7596 u21 21) u85 85),Z1650,Z1650⟩,(R Z2748 u85 85),Z3818⟩,⟨⟨Z1004,(R (R Z7020 u44 44) u108 108),Z1004,Z1004⟩,⟨(R u121 Z2096 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3106 57),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5348 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1249 u120 120),Z7318,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2418,Z3351⟩,⟨⟨Z656,Z6800,Z656,Z656⟩,⟨Z1520,(R (R Z7524 u44 44) u108 108),Z1520,Z1520⟩,Z2590,Z3642⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6918,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R (R Z2805 u102 102) u120 120),Z3862⟩,⟨⟨Z1030,Z7084,Z1030,Z1030⟩,⟨Z2160,Z7735,Z2160,Z2160⟩,(R u121 Z3150 121),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,(R (R Z5505 u56 56) u120 120),Z343,Z343⟩,⟨(R u91 Z1379 91),Z7343,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u16 Z2450 16),Z3390⟩,⟨⟨Z680,Z6824,Z680,Z680⟩,⟨Z1548,(R (R Z7548 u44 44) u108 108),Z1548,Z1548⟩,(R Z2641 u123 123),Z3716⟩,⟨⟨(R Z908 u2 2),(R (R Z6959 u21 21) u85 85),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7631 u21 21) u85 85),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u121 Z2932 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1110,(R (R Z7101 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u37 Z2281 37),Z7766,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3199,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5025 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z7135,Z1148,Z1148⟩,⟨(R Z2350 u38 38),(R (R Z7802 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R (R Z5863 u56 56) u120 120),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1429 91),Z7388,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2532 121),Z3512⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6852,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z7582 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z3786⟩,⟨⟨(R u91 Z971 91),Z6996,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),(R (R Z7672 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2981 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5146,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),Z7163,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2379 u102 102),(R (R Z7830 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3306⟩,⟨⟨(R u16 Z582 16),Z6769,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1507,Z7502,Z1507,Z1507⟩,Z2574,Z3599⟩,⟨⟨(R Z774 u80 80),Z6876,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z7601 u21 21) u85 85),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2776 u38 38) u56 56),Z3825⟩,⟨⟨Z1011,Z7033,Z1011,Z1011⟩,⟨(R u121 Z2109 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3116 57),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R Z5386 u56 56) u120 120),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7323 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2429 u103 103),Z3359⟩,⟨⟨(R Z666 u69 69),(R (R Z6808 u21 21) u85 85),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1529,Z7529,Z1529,Z1529⟩,Z2594,Z3661⟩,⟨⟨(R u65 Z866 65),(R (R Z6925 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7618 u21 21) u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2829 u56 56),Z3873⟩,⟨⟨Z1034,(R (R Z7088 u44 44) u108 108),Z1034,Z1034⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7750 u44 44) u108 108),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3172,(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5606,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1388 91),(R (R Z7355 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2464,Z3417⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z6829,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1552,Z7552,Z1552,Z1552⟩,(R Z2646 u123 123),Z3724⟩,⟨⟨Z918,(R (R Z6963 u21 21) u85 85),Z918,Z918⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z7645 u44 44) u108 108),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u121 Z2942 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1114,Z7108,Z1114,Z1114⟩,⟨Z2299,(R (R Z7776 u44 44) u108 108),Z2299,Z2299⟩,Z3206,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4917 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1135,Z7115,Z1135,Z1135⟩,⟨(R u101 Z2313 101),(R (R Z7781 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨(R u1 Z417 1),Z5736,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1398 27),(R (R Z7363 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2484 u80 80) u108 108),Z3446⟩,⟨⟨(R u10 Z689 10),Z6839,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1566 27),(R (R Z7568 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2662,Z3746⟩,⟨⟨Z931,(R (R Z6969 u21 21) u85 85),Z931,Z931⟩,⟨(R u101 Z1901 101),Z7650,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5053 u56 56) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1173,Z7146,Z1173,Z1173⟩,⟨Z2356,(R (R Z7819 u44 44) u108 108),Z2356,Z2356⟩,Z3270⟩,⟨⟨(R u91 Z541 91),(R (R Z6724 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1470 u25 25),(R (R Z7489 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2551,Z3550⟩,⟨⟨(R u16 Z732 16),(R (R Z6864 u44 44) u108 108),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1622 16),(R (R Z7589 u21 21) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u37 Z2714 37),Z3805⟩,⟨⟨Z985,Z7004,Z985,Z985⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7680,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3091,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5261,Z141,Z141⟩,⟨(R Z1222 u8 8),Z7309,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2389,Z7836,Z2389,Z2389⟩,(R Z3315 u120 120)⟩,⟨⟨Z618,Z6775,Z618,Z618⟩,⟨Z1512,Z7507,Z1512,Z1512⟩,Z2582,Z3620⟩,⟨⟨(R u16 Z787 16),Z6881,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R Z7607 u21 21) u85 85),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38)⟩,Z2786,Z3839⟩,⟨⟨Z1021,Z7057,Z1021,Z1021⟩,⟨(R u10 Z2126 10),(R (R Z7717 u44 44) u108 108),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z3136 121),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5412 u56 56) u120 120),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1344,(R (R Z7330 u21 21) u85 85),Z1344,Z1344⟩,Z2437,Z3378⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R (R Z6813 u21 21) u85 85),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1540,Z7538,Z1540,Z1540⟩,(R Z2618 u59 59),Z3689⟩,⟨⟨Z892,Z6948,Z892,Z892⟩,⟨(R u100 Z1851 100),(R (R Z7623 u21 21) u85 85),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2853 u103 103) u120 120),Z3886⟩,⟨⟨Z1039,Z7094,Z1039,Z1039⟩,⟨Z2211,Z7755,Z2211,Z2211⟩,Z3180,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4970,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z7128,Z1139,Z1139⟩,⟨(R u101 Z2322 101),Z7789,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3239⟩,⟨⟨(R u10 Z463 10),(R (R Z5749 u56 56) u120 120),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1421 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),Z3472⟩,⟨⟨Z706,Z6843,Z706,Z706⟩,⟨(R u91 Z1585 91),(R (R Z7572 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2677,Z3752⟩,⟨⟨(R u27 Z938 27),Z6978,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1961 37),(R (R Z7660 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2974 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5115,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,(R (R Z7153 u44 44) u108 108),Z1184,Z1184⟩,⟨Z2362,(R (R Z7823 u44 44) u108 108),Z2362,Z2362⟩,Z3280⟩,⟨⟨(R u91 Z554 91),(R (R Z6741 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7493 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2558,Z3572⟩,⟨⟨Z764,(R (R Z6868 u44 44) u108 108),Z764,Z764⟩,⟨Z1641,(R (R Z7593 u21 21) u85 85),Z1641,Z1641⟩,(R u101 Z2734 101),Z3814⟩,⟨⟨Z1001,(R (R Z7017 u44 44) u108 108),Z1001,Z1001⟩,⟨(R u57 Z2070 57),(R (R Z7690 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5320,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7313 u44 44) u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2411,Z7849,Z2411,Z2411⟩,Z3326⟩,⟨⟨Z645,Z6795,Z645,Z645⟩,⟨Z1517,Z7520,Z1517,Z1517⟩,Z2586,Z3637⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z6894 u44 44) u108 108),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7611 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2802 u102 102) u120 120),Z3858⟩,⟨⟨Z1027,Z7064,Z1027,Z1027⟩,⟨(R u10 Z2137 10),Z7727,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z3143 121),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5443,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7336 u44 44) u108 108),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u16 Z2444 16),Z3385⟩,⟨⟨(R u10 Z676 10),Z6819,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1545,Z7545,Z1545,Z1545⟩,Z2630,Z3694⟩,⟨⟨(R Z904 u2 2),Z6953,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u100 Z1860 100),(R (R Z7628 u21 21) u85 85),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z2926 57),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1107,(R (R Z7098 u21 21) u85 85),Z1107,Z1107⟩,⟨(R (R Z2221 u108 108) u123 123),Z7761,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3195,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5008 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u85 85),Z7132,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2336,(R (R Z7799 u44 44) u108 108),Z2336,Z2336⟩,(R Z3259 u123 123)⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R (R Z5853 u56 56) u120 120),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1425 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3495⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z6849 u44 44) u108 108),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1592 91),(R (R Z7578 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u100 Z2689 100),Z3776⟩,⟨⟨(R u91 Z964 91),Z6992,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1971 37),(R (R Z7669 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2978 121),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5127,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u85 85),(R (R Z7157 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2374,(R (R Z7827 u44 44) u108 108),Z2374,Z2374⟩,Z3294⟩,⟨⟨(R u16 Z570 16),Z6765,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1504,(R (R Z7497 u21 21) u85 85),Z1504,Z1504⟩,Z2568,Z3589⟩,⟨⟨(R Z771 u80 80),Z6872,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2753,Z3820⟩,⟨⟨Z1005,(R (R Z7021 u44 44) u108 108),Z1005,Z1005⟩,⟨(R u121 Z2100 121),Z7699,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3110 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5352,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7320 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2420,Z3352⟩,⟨⟨Z657,Z6804,Z657,Z657⟩,⟨Z1524,Z7525,Z1524,Z1524⟩,Z2591,Z3644⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z6919 u21 21) u85 85),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2806,Z3864⟩,⟨⟨Z1031,Z7085,Z1031,Z1031⟩,⟨(R Z2164 u108 108),Z7743,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3158,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5587,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),(R (R Z7346 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u16 Z2451 16),Z3412⟩,⟨⟨Z681,Z6825,Z681,Z681⟩,⟨Z1549,(R (R Z7549 u44 44) u108 108),Z1549,Z1549⟩,(R Z2642 u123 123),Z3718⟩,⟨⟨(R Z909 u2 2),(R (R Z6960 u21 21) u85 85),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u100 Z1867 100),Z7633,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u121 Z2933 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1111,(R (R Z7102 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u37 Z2284 37),(R (R Z7769 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3201,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5043 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,(R (R Z7138 u44 44) u108 108),Z1157,Z1157⟩,⟨(R Z2351 u38 38),Z7803,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3264⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R (R Z5869 u56 56) u120 120),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u91 Z1430 91),Z7392,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2537 u97 97),Z3539⟩,⟨⟨Z724,(R (R Z6856 u44 44) u108 108),Z724,Z724⟩,⟨Z1606,(R (R Z7584 u21 21) u85 85),Z1606,Z1606⟩,(R u37 Z2703 37),Z3787⟩,⟨⟨(R u91 Z973 91),Z6997,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2011,Z7674,Z2011,Z2011⟩,(R u121 Z2982 121),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5174 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z7167,Z1201,Z1201⟩,⟨(R Z2380 u102 102),(R (R Z7831 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3309⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6770,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1508,Z7503,Z1508,Z1508⟩,Z2578,Z3602⟩,⟨⟨(R u16 Z778 16),Z6877,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1658 u80 80),(R (R Z7603 u21 21) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2777 u38 38) u56 56),Z3830⟩,⟨⟨Z1014,Z7036,Z1014,Z1014⟩,⟨(R Z2112 u97 97),(R (R Z7713 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z3117 57),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5397,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R (R Z7324 u21 21) u85 85),Z1307,Z1307⟩,(R Z2430 u103 103),Z3372⟩,⟨⟨(R Z668 u69 69),(R (R Z6809 u21 21) u85 85),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,Z7530,Z1534,Z1534⟩,Z2597,Z3663⟩,⟨⟨(R u65 Z872 65),Z6926,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u100 Z1845 100),(R (R Z7619 u21 21) u85 85),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2830 u56 56),Z3875⟩,⟨⟨Z1035,Z7089,Z1035,Z1035⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7751 u44 44) u108 108),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3173,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5639 u56 56) u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1390 91),Z7357,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2469,Z3420⟩,⟨⟨(R u16 Z685 16),(R (R Z6832 u44 44) u108 108),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1554 27),Z7554,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2647,Z3739⟩,⟨⟨Z921,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z921,Z921⟩,⟨(R u37 Z1879 37),Z7646,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1115,Z7109,Z1115,Z1115⟩,⟨(R u101 Z2304 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3207,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4928,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,Z7118,Z1136,Z1136⟩,⟨(R u101 Z2316 101),Z7782,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219⟩,⟨⟨(R u65 Z447 65),Z5737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),Z7371,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2485 u80 80),Z3449⟩,⟨⟨(R u10 Z690 10),Z6840,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1570 27),(R (R Z7569 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2670 u36 36) u56 56),Z3747⟩,⟨⟨Z932,Z6972,Z932,Z932⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7653 u44 44) u108 108),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u57 Z2954 57),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5077,Z88,Z88⟩,⟨(R Z1174 u21 21),Z7147,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2358,(R (R Z7820 u44 44) u108 108),Z2358,Z2358⟩,Z3271⟩,⟨⟨(R u91 Z544 91),Z6729,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7490 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2553,Z3551⟩,⟨⟨(R u16 Z733 16),(R (R Z6865 u44 44) u108 108),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1623 16),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R Z2722 u21 21),Z3810⟩,⟨⟨Z989,Z7007,Z989,Z989⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7682,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3093,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5262,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7310,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2398,Z7837,Z2398,Z2398⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z640 u5 5),Z6777,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1513,Z7510,Z1513,Z1513⟩,Z2583,Z3632⟩,⟨⟨(R u16 Z789 16),(R (R Z6888 u21 21) u85 85),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R Z7608 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,Z2788,Z3840⟩,⟨⟨Z1022,Z7058,Z1022,Z1022⟩,⟨Z2134,Z7719,Z2134,Z2134⟩,(R u121 Z3137 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5431,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7331 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2438,Z3380⟩,⟨⟨(R u16 Z673 16),(R (R Z6814 u21 21) u85 85),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1541,(R (R Z7539 u44 44) u108 108),Z1541,Z1541⟩,Z2621,Z3690⟩,⟨⟨Z896,Z6949,Z896,Z896⟩,⟨(R u100 Z1854 100),(R (R Z7624 u21 21) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1041,(R (R Z7095 u21 21) u85 85),Z1041,Z1041⟩,⟨Z2214,Z7756,Z2214,Z2214⟩,Z3181,(R (R Z4875 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4987 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z7129,Z1140,Z1140⟩,⟨Z2325,Z7791,Z2325,Z2325⟩,Z3245⟩,⟨⟨(R u10 Z472 10),Z5850,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1422 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2497 57),Z3475⟩,⟨⟨Z707,Z6844,Z707,Z707⟩,⟨(R u91 Z1586 91),(R (R Z7573 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u100 Z2681 100),Z3756⟩,⟨⟨(R u27 Z941 27),Z6983,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),Z7663,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,(R (R Z7154 u44 44) u108 108),Z1193,Z1193⟩,⟨Z2367,(R (R Z7824 u44 44) u108 108),Z2367,Z2367⟩,Z3283⟩,⟨⟨(R u91 Z555 91),Z6742,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1500,Z1500⟩,Z2559,Z3574⟩,⟨⟨Z765,Z6869,Z765,Z765⟩,⟨Z1643,(R (R Z7594 u21 21) u85 85),Z1643,Z1643⟩,(R u101 Z2738 101),Z3816⟩,⟨⟨Z1002,(R (R Z7018 u44 44) u108 108),Z1002,Z1002⟩,⟨(R u57 Z2076 57),Z7693,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z5341,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1228,Z7315,Z1228,Z1228⟩,Z2412,Z3339⟩,⟨⟨Z647,Z6796,Z647,Z647⟩,⟨Z1518,Z7522,Z1518,Z1518⟩,Z2588,Z3639⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6897,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1765,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1765,Z1765⟩,(R (R Z2803 u102 102) u120 120),Z3859⟩,⟨⟨Z1028,(R (R Z7082 u21 21) u85 85),Z1028,Z1028⟩,⟨(R Z2138 u44 44),Z7728,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3144 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5452,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7337,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u16 Z2445 16),Z3386⟩,⟨⟨(R u10 Z678 10),(R (R Z6822 u44 44) u108 108),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1546,(R (R Z7546 u44 44) u108 108),Z1546,Z1546⟩,Z2632,Z3696⟩,⟨⟨(R Z906 u2 2),Z6954,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u100 Z1863 100),(R (R Z7629 u21 21) u85 85),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R Z7099 u21 21) u85 85),Z1108,Z1108⟩,⟨Z2276,Z7763,Z2276,Z2276⟩,Z3196,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5010,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1144 u85 85),Z7133,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2341,(R (R Z7800 u44 44) u108 108),Z2341,Z2341⟩,(R Z3260 u123 123)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R (R Z5857 u56 56) u120 120),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1426 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2525 121),Z3508⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6850,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z7579 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u100 Z2693 100),Z3780⟩,⟨⟨(R u91 Z967 91),(R (R Z6994 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1972 37),(R (R Z7670 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2979 121),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5136,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u85 85),Z7159,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2376 u102 102),(R (R Z7828 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3302⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R (R Z6766 u21 21) u85 85),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1505,(R (R Z7498 u21 21) u85 85),Z1505,Z1505⟩,Z2571,Z3593⟩,⟨⟨(R Z772 u80 80),Z6873,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7599 u21 21) u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2762,Z3823⟩,⟨⟨Z1006,Z7022,Z1006,Z1006⟩,⟨(R u121 Z2102 121),Z7701,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3111 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5366,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7321 u21 21) u85 85),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2421,Z3353⟩,⟨⟨Z660,(R (R Z6806 u21 21) u85 85),Z660,Z660⟩,⟨Z1526,Z7526,Z1526,Z1526⟩,Z2592,Z3645⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6921,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u100 Z1799 100),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2817,Z3866⟩,⟨⟨Z1032,Z7086,Z1032,Z1032⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7748 u44 44) u108 108),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3166,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z5594 u56 56) u120 120),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1381 91),Z7347,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u16 Z2455 16),Z3413⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z6826,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1550,(R (R Z7550 u44 44) u108 108),Z1550,Z1550⟩,(R Z2644 u123 123),Z3719⟩,⟨⟨Z910,(R (R Z6961 u21 21) u85 85),Z910,Z910⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7636 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u121 Z2939 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1112,(R (R Z7103 u21 21) u85 85),Z1112,Z1112⟩,⟨(R u37 Z2285 37),Z7771,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3202,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5047 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,Z7139,Z1158,Z1158⟩,⟨(R Z2353 u38 38),Z7804,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265⟩,⟨⟨(R u27 Z518 27),(R (R Z5870 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,Z7393,Z1446,Z1446⟩,Z2541,Z3540⟩,⟨⟨(R u16 Z726 16),Z6859,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u16 Z1614 16),(R (R Z7585 u21 21) u85 85),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u37 Z2706 37),Z3789⟩,⟨⟨(R u91 Z977 91),Z6999,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7676,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z3074 u59 59),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5179 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z7168,Z1202,Z1202⟩,⟨(R Z2381 u102 102),(R (R Z7832 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3311 u120 120)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6771,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1509,Z7504,Z1509,Z1509⟩,Z2579,Z3604⟩,⟨⟨(R u16 Z780 16),Z6878,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1712,(R (R Z7604 u21 21) u85 85),Z1712,Z1712⟩,(R Z2778 u38 38),Z3833⟩,⟨⟨Z1016,Z7054,Z1016,Z1016⟩,⟨Z2117,(R (R Z7714 u44 44) u108 108),Z2117,Z2117⟩,(R u57 Z3118 57),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R Z5399 u56 56) u120 120),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u10 Z1321 10),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R Z2432 u103 103),Z3373⟩,⟨⟨(R Z669 u69 69),(R (R Z6810 u21 21) u85 85),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,(R (R Z7532 u44 44) u108 108),Z1536,Z1536⟩,Z2600,Z3665⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z6931,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u100 Z1847 100),(R (R Z7620 u21 21) u85 85),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2845,Z3880⟩,⟨⟨Z1036,Z7090,Z1036,Z1036⟩,⟨Z2170,(R (R Z7752 u44 44) u108 108),Z2170,Z2170⟩,Z3174,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z5643 u56 56) u120 120),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7358,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2475,Z3441⟩,⟨⟨(R u16 Z686 16),Z6833,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1560 27),Z7555,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2649,Z3742⟩,⟨⟨Z922,(R (R Z6965 u21 21) u85 85),Z922,Z922⟩,⟨(R u37 Z1880 37),Z7647,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2948 57),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1132,(R (R Z7111 u44 44) u108 108),Z1132,Z1132⟩,⟨(R u101 Z2307 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3208,(R (R Z4902 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4948 u56 56) u120 120),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z1137,(R (R Z7121 u44 44) u108 108),Z1137,Z1137⟩,⟨(R u101 Z2317 101),Z7783,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u65 Z450 65),(R (R Z5747 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z7373,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2486 u80 80) u108 108),Z3469⟩,⟨⟨Z691,(R (R Z6841 u44 44) u108 108),Z691,Z691⟩,⟨(R u91 Z1580 91),(R (R Z7570 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2673 u36 36) u56 56),Z3749⟩,⟨⟨Z933,Z6973,Z933,Z933⟩,⟨(R u37 Z1959 37),Z7654,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2955 57),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5081,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,Z7150,Z1180,Z1180⟩,⟨Z2359,(R (R Z7821 u44 44) u108 108),Z2359,Z2359⟩,Z3274⟩,⟨⟨(R u91 Z546 91),(R (R Z6735 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7491 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2554,Z3563⟩,⟨⟨Z739,(R (R Z6866 u44 44) u108 108),Z739,Z739⟩,⟨(R u16 Z1626 16),(R (R Z7591 u21 21) u85 85),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u101 Z2729 101),Z3811⟩,⟨⟨Z992,Z7008,Z992,Z992⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7683,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,Z3096,(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z5294 u56 56) u120 120),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7311,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2404,Z7839,Z2404,Z2404⟩,Z3317⟩,⟨⟨(R Z642 u5 5),(R (R Z6793 u21 21) u85 85),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1515,Z7512,Z1515,Z1515⟩,Z2584,Z3633⟩,⟨⟨(R u16 Z790 16),Z6891,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u100 Z1752 100),(R (R Z7609 u21 21) u85 85),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2797,Z3841⟩,⟨⟨Z1025,Z7060,Z1025,Z1025⟩,⟨(R u10 Z2135 10),Z7721,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z3138 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5432,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1355 u89 89),Z7333,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u16 Z2439 16),Z3382⟩,⟨⟨(R u16 Z674 16),(R (R Z6815 u21 21) u85 85),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1542,Z7540,Z1542,Z1542⟩,Z2626,Z3691⟩,⟨⟨Z898,Z6950,Z898,Z898⟩,⟨(R u100 Z1856 100),(R (R Z7625 u21 21) u85 85),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R Z7096 u21 21) u85 85),Z1095,Z1095⟩,⟨(R (R Z2219 u108 108) u123 123),Z7757,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3186,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4998 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R Z7130 u44 44) u108 108),Z1141,Z1141⟩,⟨Z2329,(R (R Z7797 u44 44) u108 108),Z2329,Z2329⟩,Z3246⟩,⟨⟨(R u10 Z475 10),Z5851,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1423 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2516 121),Z3489⟩,⟨⟨Z717,Z6845,Z717,Z717⟩,⟨(R u91 Z1590 91),(R (R Z7574 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u100 Z2687 100),Z3763⟩,⟨⟨(R u27 Z945 27),Z6986,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),(R (R Z7667 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2976 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5123 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,(R (R Z7155 u44 44) u108 108),Z1194,Z1194⟩,⟨Z2368,(R (R Z7825 u44 44) u108 108),Z2368,Z2368⟩,Z3291⟩,⟨⟨(R u91 Z557 91),Z6743,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R (R Z7495 u21 21) u85 85),Z1501,Z1501⟩,Z2560,Z3575⟩,⟨⟨Z768,Z6870,Z768,Z768⟩,⟨Z1647,(R (R Z7595 u21 21) u85 85),Z1647,Z1647⟩,(R u101 Z2740 101),Z3817⟩,⟨⟨Z1003,(R (R Z7019 u44 44) u108 108),Z1003,Z1003⟩,⟨(R u121 Z2093 121),Z7695,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5345,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1229,Z7317,Z1229,Z1229⟩,Z2415,Z3341⟩,⟨⟨Z648,(R (R Z6799 u44 44) u108 108),Z648,Z648⟩,⟨Z1519,Z7523,Z1519,Z1519⟩,Z2589,Z3641⟩,⟨⟨(R u16 Z800 16),Z6900,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2804 u102 102),Z3861⟩,⟨⟨Z1029,Z7083,Z1029,Z1029⟩,⟨Z2148,(R (R Z7734 u44 44) u108 108),Z2148,Z2148⟩,(R u121 Z3149 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5462,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7338,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2449,Z3388⟩,⟨⟨Z679,Z6823,Z679,Z679⟩,⟨Z1547,(R (R Z7547 u44 44) u108 108),Z1547,Z1547⟩,Z2639,Z3713⟩,⟨⟨(R Z907 u2 2),Z6958,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z7630 u21 21) u85 85),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u121 Z2931 121),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1109,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1109,Z1109⟩,⟨(R u37 Z2278 37),Z7764,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3198,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1146 u85 85),Z7134,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2342,(R (R Z7801 u44 44) u108 108),Z2342,Z2342⟩,(R Z3262 u123 123)⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R (R Z5858 u56 56) u120 120),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u91 Z1427 91),Z7384,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2529 121),Z3509⟩,⟨⟨(R Z721 u80 80),Z6851,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2695 u120 120),Z3784⟩,⟨⟨(R u91 Z970 91),Z6995,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1973 37),(R (R Z7671 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2980 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5144 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),Z7160,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2377 u102 102),(R (R Z7829 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3303⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z6767,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1506,(R (R Z7499 u21 21) u85 85),Z1506,Z1506⟩,Z2573,Z3596⟩,⟨⟨(R Z773 u80 80),Z6874,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z7600 u21 21) u85 85),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2774 u38 38) u56 56),Z3824⟩,⟨⟨Z1008,Z7023,Z1008,Z1008⟩,⟨(R u121 Z2106 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3112 57),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z5369 u56 56) u120 120),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7322 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2427,Z3357⟩,⟨⟨(R Z665 u69 69),(R (R Z6807 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1528,Z7528,Z1528,Z1528⟩,Z2593,Z3649⟩,⟨⟨(R u65 Z859 65),Z6922,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u100 Z1801 100),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2819,Z3868⟩,⟨⟨Z1033,Z7087,Z1033,Z1033⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7749 u44 44) u108 108),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3167,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5596,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1387 91),Z7354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2463,Z3415⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z6827,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1551,(R (R Z7551 u44 44) u108 108),Z1551,Z1551⟩,(R Z2645 u123 123),Z3721⟩,⟨⟨Z916,(R (R Z6962 u21 21) u85 85),Z916,Z916⟩,⟨(R (R u100 Z1869 100) u108 108),Z7643,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u121 Z2940 121),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1113,(R (R Z7105 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u37 Z2291 37),Z7774,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z5051 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z7144,Z1167,Z1167⟩,⟨(R Z2354 u38 38),Z7810,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3267⟩,⟨⟨(R u27 Z522 27),(R (R Z6718 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z7394,Z1447,Z1447⟩,Z2547,Z3545⟩,⟨⟨(R u16 Z728 16),Z6861,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1620 16),(R (R Z7586 u21 21) u85 85),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u37 Z2708 37),Z3792⟩,⟨⟨(R u91 Z979 91),(R (R Z7002 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7678,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5241,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z7169,Z1206,Z1206⟩,⟨Z2382,Z7833,Z2382,Z2382⟩,(R Z3312 u120 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6772 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1510,(R (R Z7505 u44 44) u108 108),Z1510,Z1510⟩,Z2580,Z3613⟩,⟨⟨(R u16 Z781 16),Z6879,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R (R Z2779 u38 38) u56 56),Z3835⟩,⟨⟨Z1018,(R (R Z7055 u21 21) u85 85),Z1018,Z1018⟩,⟨Z2122,(R (R Z7715 u44 44) u108 108),Z2122,Z2122⟩,(R u57 Z3123 57),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5404 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u10 Z1324 10),(R (R Z7328 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2434 u103 103),Z3375⟩,⟨⟨(R Z670 u69 69),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1538,Z7533,Z1538,Z1538⟩,Z2604,Z3668⟩,⟨⟨Z883,(R (R Z6946 u21 21) u85 85),Z883,Z883⟩,⟨(R u100 Z1848 100),(R (R Z7621 u21 21) u85 85),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2847,Z3881⟩,⟨⟨Z1037,Z7091,Z1037,Z1037⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7753 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3175,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5661,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1395 27),Z7359,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2482 u108 108),Z3443⟩,⟨⟨(R u16 Z687 16),Z6835,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1564 27),Z7560,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2651,Z3743⟩,⟨⟨Z929,(R (R Z6967 u21 21) u85 85),Z929,Z929⟩,⟨(R u37 Z1885 37),Z7648,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2950 57),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1133,Z7113,Z1133,Z1133⟩,⟨(R u101 Z2310 101),(R (R Z7779 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3209,(R (R Z4903 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24319 ok24319)
