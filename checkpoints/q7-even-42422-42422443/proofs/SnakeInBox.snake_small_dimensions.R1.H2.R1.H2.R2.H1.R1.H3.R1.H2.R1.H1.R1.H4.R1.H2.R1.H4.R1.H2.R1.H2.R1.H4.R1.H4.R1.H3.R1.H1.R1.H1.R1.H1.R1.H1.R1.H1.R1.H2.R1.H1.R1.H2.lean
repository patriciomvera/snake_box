import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543863340) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 120955675049996) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 8191345275000580702288) (lf 1695823) (lf 1695823)) (lf 15906709713)) (node (node (lf 110512261243017) (lf 1035951072684589152) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 8781695092272004923406) (lf 3154436111) (lf 3154436111)) (lf 8255152219) (lf 16980599021)) (node (node (lf 10330428900450345598984) (lf 136354475212896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004373065261210) (lf 8191291205416773091360) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15101305041) (lf 3522841)) (node (node (lf 52228882882575) (lf 8781496930589865377800) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953526433) (lf 129756331606096) (lf 12953526433) (lf 12953526433)) (lf 57731273498665) (lf 3408215))) (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 8117288046444081840142) (lf 11745435815) (lf 11745435815)) (node (lf 16040714439) (lf 8707908158857985982556) (lf 16040714439) (lf 16040714439)) (lf 8121131109)) (node (node (lf 1206988891270258698) (lf 92369446043676) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474180087848) (lf 103364428267546) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 51133398294557) (lf 1720444884831944766)) (node (node (lf 8043492070650799079562) (lf 900825489865179176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95509714830349899516968988) (lf 122056797306916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 55531981545509) (lf 3440943)) (node (node (lf 7010483411371519295630) (lf 8707908112678497615880) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276696404162) (lf 130857722298476) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15638012073) (lf 3457381))) (node (node (node (lf 4630618117) (lf 1144021518205829148) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 122055320911886) (lf 7046766601) (lf 7046766601)) (lf 14698586323) (lf 16443416757)) (node (node (lf 927837191354310794) (lf 126455112319016) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564857) (lf 108861986488346) (lf 1564857) (lf 1564857)) (lf 1135028616763703452) (lf 1843393)) (node (node (lf 4093911069) (lf 7231763262812585050120) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401632412) (lf 8117504231320823922724) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 134705812644037) (lf 3440955)) (node (node (lf 10625756967207516225564) (lf 7674566187574735667212) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486466157489704943750) (lf 108864805060676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792478765) (lf 3285391))) (node (node (node (lf 2617368583) (lf 1144021519279570988) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 8117504219226196017166) (lf 4094009357) (lf 4094009357)) (lf 120960574963908) (lf 16980599019)) (node (node (lf 2080563219) (lf 136351119769646) (lf 2080563219) (lf 2080563219)) (node (lf 8120639513) (lf 8707601881097975398432) (lf 8120639513) (lf 8120639513)) (lf 9371954918370892693662) (lf 3260685)) (node (node (lf 121506840682637) (lf 6936714436824497684488) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 130854501072956) (lf 12819325087) (lf 12819325087)) (lf 13208364209916567371814) (lf 3162439)) (node (node (lf 1351717) (lf 103363488743436) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 114362497499206) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13503516619794991923246) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 8707854071681992327180) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465167) (lf 8781713142954398154832) (lf 5436465167) (lf 5436465167)) (lf 958563)) (node (node (lf 7379454317793297612932) (lf 1144050657881211000) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 7674566195271317061658) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14967087323) (lf 16980549869)) (node (node (lf 87971199107208) (lf 7822203197156533583896) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026805) (lf 122056528871456) (lf 35738222026805) (lf 35738222026805)) (lf 1013431976714698912) (lf 3326235)) (node (node (lf 88521357615247) (lf 8781532959386884407304) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 1900648) (lf 1614019) (lf 1614019)) (lf 1621361843598295080) (lf 3244381))) (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 7305649321597894688782) (lf 15503515811) (lf 15503515811)) (lf 16040714383) (lf 8389566549)) (node (node (lf 85771370446980) (lf 123155772080156) (lf 85771370446980) (lf 85771370446980)) (node (lf 167130062749736) (lf 122056126218266) (lf 167130062749736) (lf 167130062749736)) (lf 12839366271999406669852) (lf 140204578824415)) (node (node (lf 1286173) (lf 8412553061706957799468) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7231970443788607258660) (lf 139100906021021) (lf 139100906021021)) (lf 64328745918533) (lf 3309873)) (node (node (lf 8191210140627843072142) (lf 6936615359831718608908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276495052932) (lf 8781532987974186729532) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315742819) (lf 3457383))) (node (node (node (lf 9463472261) (lf 1008913529518686238) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8560136005003482988558) (lf 128104447402121) (lf 128104447402121)) (lf 14698569875) (lf 1693419988130267192)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 8781587012478017601562) (lf 1564823) (lf 1564823)) (lf 53332690001951) (lf 3252619)) (node (node (lf 51131384602653) (lf 8707502788712033533960) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592287) (lf 129753378816036) (lf 4362592287) (lf 4362592287)) (lf 134706081079461) (lf 3350935)) (node (node (lf 106113677910173) (lf 90169349013516) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107132035271) (lf 120959433146436) (lf 128107132035271) (lf 128107132035271)) (lf 13429788191944845590572) (lf 3359091))) (node (node (node (lf 13355786375) (lf 1008913530995081268) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 120955809267726) (lf 59926403915789) (lf 59926403915789)) (lf 134155184283844) (lf 17114816731)) (node (node (lf 10268893319) (lf 105565599039546) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 120957017227296) (lf 16711622837) (lf 16711622837)) (lf 53332690051105) (lf 3211535)) (node (node (lf 990879889489084556) (lf 103363220307976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 120959433146436) (lf 17114325151) (lf 17114325151)) (lf 131407277777095) (lf 3162443)) (node (node (lf 55528894308389) (lf 107761535320076) (lf 55528894308389) (lf 55528894308389)) (node (lf 647179) (lf 120959567364166) (lf 647179) (lf 647179)) (lf 17114718439) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 13087801408) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 84671925010446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449862223) (lf 130856648556636) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 122891) (lf 95667712540696) (lf 122891) (lf 122891)) (node (lf 130853629116558) (lf 90170288537626) (lf 130853629116558) (lf 130853629116558)) (lf 14967070931) (lf 16980484285)) (node (node (lf 101165808427144) (lf 9371657643955939688476) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723570860085) (lf 8781641058972081029152) (lf 68723570860085) (lf 68723570860085)) (lf 15504023779) (lf 3277089)) (node (node (lf 105014166282383) (lf 8781587002582412951560) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 127558113624156) (lf 1613893) (lf 1613893)) (lf 15638257865) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 8560027918612425900046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 22549241934) (lf 16712114405)) (node (node (lf 9961593097067773902854) (lf 94569274638376) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 7231970438291049119770) (lf 103916265447589) (lf 103916265447589)) (lf 123709890978005) (lf 2089209)) (node (node (lf 51129505521691) (lf 9371972904725949218860) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472877) (lf 8117450188125295378468) (lf 139101174472877) (lf 139101174472877)) (lf 107598382910851810972958756) (lf 3359031)) (node (node (lf 53328528793625) (lf 8117206980551277395980) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106338197510) (lf 120958896275516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13355992209000642732130) (lf 3441003))) (node (node (node (lf 13221601413) (lf 1026927928699289640) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 8560172033800502018062) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 5704933445) (lf 2056315)) (node (node (lf 5704491033) (lf 136350985551916) (lf 5704491033) (lf 5704491033)) (node (lf 3825639465) (lf 129752707727386) (lf 3825639465) (lf 3825639465)) (lf 105785658228184424664121374) (lf 3383707)) (node (node (lf 51131384569869) (lf 7231817306008113594376) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 8781641061171104284708) (lf 8523341883) (lf 8523341883)) (lf 9003074085041039229092) (lf 3522881)) (node (node (lf 8265006124671624773784) (lf 107761535320076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114912455598217) (lf 130855037943876) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639781) (lf 3539315))) (node (node (node (lf 13355901063) (lf 1116999922857476160) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 130851414065166) (lf 130303739076749) (lf 130303739076749)) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 10671546503) (lf 138551351017536) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 103364830920736) (lf 16711622825) (lf 16711622825)) (lf 1585320401457250336) (lf 3326223)) (node (node (lf 990895282853224588) (lf 120955406614536) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362575905) (lf 130855037943876) (lf 4362575905) (lf 4362575905)) (lf 131407143297191) (lf 3342667)) (node (node (lf 88255274378863047984037892) (lf 8191246158425383026700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794255) (lf 130855172161606) (lf 1794255) (lf 1794255)) (lf 140203773452463) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 8559982882616152113166) (lf 6912548903) (lf 6912548903)) (node (lf 14966989007) (lf 129757942218856) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 4362461229) (lf 90170288537626) (lf 4362461229) (lf 4362461229)) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 85232590957988797898440714) (lf 8265105201110486532124) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 108862657576996) (lf 68723839311901) (lf 68723839311901)) (lf 15504007331) (lf 3195173)) (node (node (lf 122606218076311) (lf 129751499767816) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940565910645915652) (lf 129757271130206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638241481) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1035935126880305176) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 108861181181966) (lf 2751766537) (lf 2751766537)) (lf 123159329751240) (lf 16980549845)) (node (node (lf 96217938911367) (lf 13423149096) (lf 96217938911367) (lf 96217938911367)) (node (lf 134152768102564) (lf 107762474844186) (lf 134152768102564) (lf 134152768102564)) (lf 139103053717661) (lf 2072801)) (node (node (lf 33537051025421) (lf 8707493781512778776584) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905906333) (lf 7674737337554715590692) (lf 139100905906333) (lf 139100905906333)) (lf 130307497681093) (lf 3506487)) (node (node (lf 53330676293661) (lf 7305604284502109274124) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093634) (lf 130854501072956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3260781))) (node (node (node (lf 1543577607) (lf 1008913530458210348) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 108861181181966) (lf 1417261) (lf 1417261)) (lf 7852433477) (lf 8389615675)) (node (node (lf 10182981059645553131524) (lf 13423198254) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4362543129) (lf 90170691190816) (lf 4362543129) (lf 4362543129)) (lf 9371954918371161194702) (lf 3326217)) (node (node (lf 103914386186381) (lf 8559982879317617229832) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1540156) (lf 12953575611) (lf 12953575611)) (lf 9003074085041038983332) (lf 3227973)) (node (node (lf 1306097770557636643) (lf 122055186694156) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 936859236700815496) (lf 8781650085962545086532) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135037413930598572) (lf 3424633))) (node (node (node (lf 1188963496369373188) (lf 1026938375871692886) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129753983254668) (lf 8781641049076476379150) (lf 129753983254668) (lf 129753983254668)) (lf 122060220711062) (lf 68727329366109)) (node (node (lf 1677910025) (lf 15302459492) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751533025091610) (lf 8707745996286051516448) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 123710025212065) (lf 3277077)) (node (node (lf 18144022421519) (lf 130851011411976) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575613) (lf 1704016) (lf 12953575613) (lf 12953575613)) (lf 1071984270166769830) (lf 3260753)) (node (node (lf 99517145063587) (lf 8117504218126684389388) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925339) (lf 120960238452816) (lf 1925339) (lf 1925339)) (lf 1958121) (lf 13087506460))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 122055186694156) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465223) (lf 8781641085360360095824) (lf 5436465223) (lf 5436465223)) (lf 1941713)) (node (node (lf 756688309476966532) (lf 1117015865977405536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228243471) (lf 8781713106670514438158) (lf 4228243471) (lf 4228243471)) (lf 6241869851) (lf 16980599005)) (node (node (lf 88520954929289) (lf 136354877866086) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451571470490) (lf 8707800039481580060704) (lf 137451571470490) (lf 137451571470490)) (lf 123709890896033) (lf 3162395)) (node (node (lf 86441664369572614550798358) (lf 107761266884616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 869299194305118368) (lf 130855843250256) (lf 869299194305118368) (lf 869299194305118368)) (lf 66527500754985) (lf 3424599))) (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 8781370833098833657870) (lf 11342766215) (lf 11342766215)) (node (lf 13893165199) (lf 8781695136252470034526) (lf 13893165199) (lf 13893165199)) (lf 8121131093)) (node (node (lf 9887652997285959254020) (lf 94568469331996) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167128854790184) (lf 107762474844186) (lf 167128854790184) (lf 167128854790184)) (lf 68725987057749) (lf 17114816735)) (node (node (lf 8043618172539944263818) (lf 1008916278968844328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187757) (lf 127554355527716) (lf 106115557187757) (lf 106115557187757)) (lf 59930430971973) (lf 3178801)) (node (node (lf 8191075032088930599054) (lf 8781695088973470040072) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954873085387358340) (lf 7305793462074738245692) (lf 954873085387358340) (lf 954873085387358340)) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 303109) (lf 878300893987373086) (lf 303109) (lf 303109)) (node (lf 57728185999369) (lf 127552879132686) (lf 57728185999369) (lf 57728185999369)) (lf 14295916691) (lf 9298276040562678857908)) (node (node (lf 7600842271574514024582) (lf 136350717116456) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515687) (lf 8117504225823265783834) (lf 1515687) (lf 1515687)) (lf 1135030266232471708) (lf 1144052860462039232)) (node (node (lf 6241394717) (lf 78074452492296) (lf 6241394717) (lf 6241394717)) (node (lf 9298023808193998979228) (lf 120957285662756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 134705812644005) (lf 3522875)) (node (node (lf 10625756967207516225560) (lf 87970325725196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 114912455614661) (lf 8117459212916736180292) (lf 114912455614661) (lf 114912455614661)) (lf 1639378441399517284) (lf 3309935))) (node (node (node (lf 4764852231) (lf 963877534318641198) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 8191291195521168441358) (lf 7315365933) (lf 7315365933)) (lf 134155184283858) (lf 16980599003)) (node (node (lf 5838725143) (lf 102266661453876) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 8781388857392947822624) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 121508719763613) (lf 7231862342004387381256) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325179) (lf 108864805060676) (lf 17114325179) (lf 17114325179)) (lf 13208337187768711561254) (lf 3211591)) (node (node (lf 55528088969251) (lf 8117414146134136815628) (lf 55528088969251) (lf 55528088969251)) (node (lf 647235) (lf 8191291226307494019142) (lf 647235) (lf 647235)) (lf 13503584176538449985582) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 13087703092) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 8781641047976964751372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 122060555403356) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 900812294652502150) (lf 85772107743256) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 87971265249306) (lf 131403384938639) (lf 131403384938639)) (lf 14832853203) (lf 16980549853)) (node (node (lf 101165808427158) (lf 6346391615862070296604) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026781) (lf 127554087092256) (lf 35738222026781) (lf 35738222026781)) (lf 6913040483) (lf 3440927)) (node (node (lf 105014166282395) (lf 108860778528776) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 1933420) (lf 1630403) (lf 1630403)) (lf 15638257893) (lf 3277149))) (node (node (node (lf 1335443) (lf 878297595049787416) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 90169483231246) (lf 11745419399) (lf 11745419399)) (lf 1712209) (lf 8389566517)) (node (node (lf 94567463469188) (lf 92369580261406) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 127553684439066) (lf 1482805) (lf 1482805)) (lf 12839492374438441861148) (lf 140203773386943)) (node (node (lf 2214830107) (lf 8412679162496524402732) (lf 2214830107) (lf 2214830107)) (node (lf 106115557138605) (lf 7305757420083579682852) (lf 106115557138605) (lf 106115557138605)) (lf 59930162274341) (lf 3326257)) (node (node (lf 8191210140077751713934) (lf 7305550241306580729868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 108864268189756) (lf 1630279) (lf 1630279)) (lf 8255283307) (lf 3539303))) (node (node (node (lf 11074084997) (lf 1144021518340046878) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7305793436785970806798) (lf 101716168319113) (lf 101716168319113)) (lf 1744981) (lf 206716307144760)) (node (node (lf 14161240211) (lf 117659287601196) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 120956614574106) (lf 1368215) (lf 1368215)) (lf 69825498701855) (lf 3318163)) (node (node (lf 4093878285) (lf 6051225685288554807304) (lf 4093878285) (lf 4093878285)) (node (lf 8523358271) (lf 130852890460196) (lf 8523358271) (lf 8523358271)) (lf 130307497435301) (lf 3375425)) (node (node (lf 123705863954585) (lf 7231862344203410636812) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614601) (lf 122058944790596) (lf 114912455614601) (lf 114912455614601)) (lf 1639378441399468076) (lf 3391859))) (node (node (node (lf 10134610055) (lf 1026927929504596020) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 122055320911886) (lf 59927477723149) (lf 59927477723149)) (lf 1761367) (lf 17114816699)) (node (node (lf 14429659287) (lf 123157785346106) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 122056528871456) (lf 12953526441) (lf 12953526441)) (lf 53332689952801) (lf 3244303)) (node (node (lf 990895282853224602) (lf 107761266884616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1581121) (lf 122058944790596) (lf 1581121) (lf 1581121)) (lf 128108608413863) (lf 3195211)) (node (node (lf 55528894341157) (lf 7674737324360576057356) (lf 55528894341157) (lf 55528894341157)) (node (lf 876635) (lf 122059079008326) (lf 876635) (lf 876635)) (lf 16040911023) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1638595) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7231817309306648477710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989263) (lf 127558247841886) (lf 6375989263) (lf 6375989263)) (lf 2007251)) (node (node (lf 221195) (lf 98966247473176) (lf 221195) (lf 221195)) (node (lf 130854635823246) (lf 6936714446720102334490) (lf 130854635823246) (lf 130854635823246)) (lf 16846151899) (lf 16980353213)) (node (node (lf 1269787) (lf 900812294920142876) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 8707908125872637149216) (lf 68723570860077) (lf 68723570860077)) (lf 15772459235) (lf 3326241)) (node (node (lf 122606352326799) (lf 120955406614536) (lf 122606352326799) (lf 122606352326799)) (node (lf 1459221260487139394) (lf 129757136912476) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 15638257833) (lf 3375457))) (node (node (node (lf 1089541) (lf 963877532842246168) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 8707601871202370748430) (lf 1384489) (lf 1384489)) (lf 184724396580942) (lf 16712114389)) (node (node (lf 9961593105863866925062) (lf 95668786282536) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103366442524836) (lf 103364428267546) (lf 103366442524836) (lf 103366442524836)) (lf 139103053766869) (lf 2089185)) (node (node (lf 1946378253) (lf 8412724220483030745172) (lf 1946378253) (lf 1946378253)) (node (lf 103915996946589) (lf 8191237164420267802660) (lf 103915996946589) (lf 103915996946589)) (lf 107598678076773038304034852) (lf 3408183)) (node (node (lf 53330676293663) (lf 8781289767206029213708) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007486189767) (lf 122058407919676) (lf 127007486189767) (lf 127007486189767)) (lf 16040960235) (lf 3178861))) (node (node (node (lf 13221798021) (lf 878300894926897196) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 8707745986390446866446) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 64327672045637) (lf 8523849851)) (node (node (lf 5704687641) (lf 138550008840236) (lf 5704687641) (lf 5704687641)) (node (lf 3825639449) (lf 130852219371546) (lf 3825639449) (lf 3825639449)) (lf 123710025162911) (lf 3178761)) (node (node (lf 88521223397517) (lf 7674539163777948139528) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228243487) (lf 8781650068370359042084) (lf 4228243487) (lf 4228243487)) (lf 8707908163813707907236) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 114358605185036) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595131529) (lf 8191345268403510935620) (lf 128106595131529) (lf 128106595131529)) (lf 16980484325) (lf 3252619))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 8191345238716696985614) (lf 130304812884109) (lf 130304812884109)) (lf 122060220809414) (lf 2072701)) (node (node (lf 14429708439) (lf 14228717652) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 8117414157129253093408) (lf 16711622809) (lf 16711622809)) (lf 1585320401323032608) (lf 3178773)) (node (node (lf 1302559) (lf 122054918258696) (lf 1302559) (lf 1302559)) (node (lf 4362543137) (lf 1622086) (lf 4362543137) (lf 4362543137)) (lf 1071984270166999238) (lf 3178833)) (node (node (lf 88255274414894044026257412) (lf 8707754992490189996044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695883) (lf 8707854103567829532742) (lf 1695883) (lf 1695883)) (lf 9372022478413690945710) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 1335429) (lf 1335429)) (node (lf 6912532515) (lf 7231844330904412749838) (lf 6912532515) (lf 6912532515)) (node (lf 16040730831) (lf 130857453863016) (lf 16040730831) (lf 16040730831)) (lf 137455329886418)) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 4362461225) (lf 8191093043734633545754) (lf 4362461225) (lf 4362461225)) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 87421711769747) (lf 9371909845535072895004) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810925) (lf 114360215797796) (lf 68723570810925) (lf 68723570810925)) (lf 8634112179769926238370) (lf 3227941)) (node (node (lf 122606218076303) (lf 130851011411976) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377215173) (lf 130856782774366) (lf 125908377215173) (lf 125908377215173)) (lf 15638241449) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 114358739402766) (lf 7046766629) (lf 7046766629)) (lf 5839167571) (lf 16980549813)) (node (node (lf 783713206178758790) (lf 116559507521576) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134153036538020) (lf 8191237158922709663770) (lf 134153036538020) (lf 134153036538020)) (lf 1135030266232520916) (lf 2072769)) (node (node (lf 51129237069837) (lf 5682236760618164142088) (lf 51129237069837) (lf 51129237069837)) (node (lf 7084401006900703232156) (lf 108862657576996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 130307497681061) (lf 3522871)) (node (node (lf 53330676293657) (lf 7674539165976971395084) (lf 53330676293657) (lf 53330676293657)) (node (lf 7896134315035445444742) (lf 8707854098070271393852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1026927928967725100) (lf 2617319431) (lf 2617319431)) (node (lf 4094009381) (lf 8191246159524894654478) (lf 4094009381) (lf 4094009381)) (lf 121510330785989) (lf 8523833435)) (node (node (lf 1237015) (lf 116559910174766) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 7231862355198526914592) (lf 8120705081) (lf 8120705081)) (lf 8265145767599913156766) (lf 3178765)) (node (node (lf 121506572230797) (lf 8781343808202534502408) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 120958896275516) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3260741)) (node (node (lf 11208532131) (lf 127552744914956) (lf 11208532131) (lf 11208532131)) (node (lf 8560226109437932765320) (lf 8707908145663846449220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999) (lf 3449251))) (node (node (node (lf 1188972292462395396) (lf 1035945575126450262) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989961356) (lf 8560289127390813863950) (lf 129754989961356) (lf 129754989961356)) (lf 999917328870719638) (lf 68726792364093)) (node (node (lf 18143619768329) (lf 15436677222) (lf 18143619768329) (lf 18143619768329)) (node (lf 105016045559963) (lf 108862389141536) (lf 105016045559963) (lf 105016045559963)) (lf 15101321425) (lf 3326229)) (node (node (lf 34636831121423) (lf 7231970428395444469768) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575585) (lf 120960238452816) (lf 12953575585) (lf 12953575585)) (lf 1071983720075411622) (lf 3293521)) (node (node (lf 125905424130211) (lf 8191291194421656813580) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794187) (lf 122059750096976) (lf 1794187) (lf 1794187)) (lf 16040927441) (lf 13087522846))))) (node (node (node (node (node (lf 286725) (lf 11678081070) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 129751768203276) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376005711) (lf 8707863116264642429008) (lf 6376005711) (lf 6376005711)) (lf 1908945)) (node (node (lf 900803497552822404) (lf 1144037463741677664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600047) (lf 87971265249306) (lf 7449600047) (lf 7449600047)) (lf 6376087579) (lf 16980598973)) (node (node (lf 101715631349897) (lf 6346382606463792283672) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451705688218) (lf 8781587015776552484896) (lf 137451705688218) (lf 137451705688218)) (lf 15101304993) (lf 3195163)) (node (node (lf 86441664369572614550765582) (lf 8560172030501967134728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 565315) (lf 1802332) (lf 565315) (lf 565315)) (lf 66527500738601) (lf 3473751))) (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 90169483231246) (lf 15503532199) (lf 15503532199)) (lf 16040845519) (lf 8121131061)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062766124) (lf 108861986488346) (lf 167130062766124) (lf 167130062766124)) (lf 53332555767837) (lf 17114718431)) (node (node (lf 8043618171440365453450) (lf 1026930677478359080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 129753378816036) (lf 106115557187741) (lf 106115557187741)) (lf 59930430971941) (lf 3211569)) (node (node (lf 8191210140627843104918) (lf 5903597691702104670220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 107764756545596) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1925227) (lf 3408231))) (node (node (node (lf 565253) (lf 878304192522305566) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 129751902421006) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14698602707) (lf 2039929)) (node (node (lf 221203) (lf 98967589650476) (lf 221203) (lf 221203)) (node (lf 1515671) (lf 8560226083593100328986) (lf 1515671) (lf 1515671)) (lf 1826911) (lf 3162371)) (node (node (lf 33537319477261) (lf 8117206978352254140424) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592315) (lf 122056797306916) (lf 4362592315) (lf 4362592315)) (lf 128108474179749) (lf 3195197)) (node (node (lf 10625756967207516209176) (lf 8117288045344570212364) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 128106595147973) (lf 8191246189211708604484) (lf 128106595147973) (lf 128106595147973)) (lf 1639370194860933164) (lf 3342703))) (node (node (node (lf 9597689991) (lf 1008913530592428078) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 8707800029585975410702) (lf 7315234829) (lf 7315234829)) (lf 134154714497220) (lf 16980598971)) (node (node (lf 10268893331) (lf 105565196386356) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 103364830920736) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 3326221)) (node (node (lf 121508719730829) (lf 90169080578056) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 114362363281476) (lf 12819226783) (lf 12819226783)) (lf 131407277777123) (lf 3227975)) (node (node (lf 29140078370853) (lf 8560136003903971360780) (lf 29140078370853) (lf 29140078370853)) (node (lf 745551) (lf 8707800060372300988486) (lf 745551) (lf 745551)) (lf 16040943847) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 13087752250) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 8707908114877520871436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731143) (lf 127558113624156) (lf 7449731143) (lf 7449731143)) (lf 1666398940121808978)) (node (node (lf 900812294652502148) (lf 92369177608216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 8117288053041151606810) (lf 131404458745999) (lf 131404458745999)) (lf 16846135515) (lf 16980549821)) (node (node (lf 101165338640520) (lf 7895918118056491204636) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311931) (lf 129753110380576) (lf 68723839311931) (lf 68723839311931)) (lf 7181492323) (lf 3178785)) (node (node (lf 122606352326811) (lf 8560181037701221892104) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 1949806) (lf 1728707) (lf 1728707)) (lf 128108608659625) (lf 3342685))) (node (node (node (lf 1597587) (lf 878300893584719896) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8117306060842591354894) (lf 15503581351) (lf 15503581351)) (lf 184724396580942) (lf 7852564565)) (node (node (lf 94568470126730) (lf 95668115193886) (lf 94568470126730) (lf 94568470126730)) (node (lf 4094074917) (lf 129752707727386) (lf 4094074917) (lf 4094074917)) (lf 12839492372788973043740) (lf 1148555359906676926)) (node (node (lf 18143888236557) (lf 8412724198492798189612) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557138589) (lf 103365099356196) (lf 106115557138589) (lf 106115557138589)) (lf 107598678076773038304280644) (lf 3375413)) (node (node (lf 1318945) (lf 7674485122781442850828) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 8560181066288524214332) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7449960547) (lf 3228009))) (node (node (node (lf 13221568645) (lf 878296496611885096) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 107761669537806) (lf 128104447385737) (lf 128104447385737)) (lf 51132995625029) (lf 1693419988130267192)) (node (node (lf 115459056910483) (lf 123156845821996) (lf 115459056910483) (lf 115459056910483)) (node (lf 104465954029718) (lf 122056126218266) (lf 104465954029718) (lf 104465954029718)) (lf 69825364451359) (lf 3514795)) (node (node (lf 6241361933) (lf 84671522357256) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 8191345250811324891172) (lf 4228341807) (lf 4228341807)) (lf 134705543946405) (lf 3408193)) (node (node (lf 123705863938201) (lf 90169349013516) (lf 123705863938201) (lf 123705863938201)) (node (lf 128106595147913) (lf 127556503011396) (lf 128106595147913) (lf 128106595147913)) (lf 15906726117) (lf 3424627))) (node (node (node (lf 11208351879) (lf 963877535123947578) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 127552879132686) (lf 103915460010125) (lf 103915460010125)) (lf 1540282755446358038) (lf 16846250171)) (node (node (lf 10671546515) (lf 138550948364346) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 127554087092256) (lf 12953526425) (lf 12953526425)) (lf 53332555735073) (lf 3260687)) (node (node (lf 8117414157133615939724) (lf 114358336749576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592317) (lf 127556503011396) (lf 4362592317) (lf 4362592317)) (lf 131407143526599) (lf 3244363)) (node (node (lf 88253503491431971867082756) (lf 108861046964236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328519692063621130) (lf 127556637229126) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 17114718383) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 7674539167076483022862) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731087) (lf 129757271130206) (lf 7449731087) (lf 7449731087)) (lf 2056419)) (node (node (lf 1155211) (lf 105563317338136) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 7231862351899992031258) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967070875) (lf 139104664527069)) (node (node (lf 85232590831888008332066826) (lf 7084324429206577840156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977629) (lf 103365099356196) (lf 35738221977629) (lf 35738221977629)) (lf 15369789603) (lf 3457315)) (node (node (lf 122608365609119) (lf 122054918258696) (lf 122608365609119) (lf 122608365609119)) (node (lf 1459212463387459588) (lf 130856648556636) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 103363622961166) (lf 2751782949) (lf 2751782949)) (lf 22549364817) (lf 16712114357)) (node (node (lf 9961593105864873598986) (lf 98967321215016) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 8117414153830718210074) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 121510733455517) (lf 2089153)) (node (node (lf 4093878299) (lf 5239505895649074839560) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971885) (lf 8707745998485074772004) (lf 139100905971885) (lf 139100905971885)) (lf 128108474425541) (lf 3424567)) (node (node (lf 35736342732825) (lf 5903651734897633214476) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520135) (lf 127555966140476) (lf 127007083520135) (lf 127007083520135)) (lf 15906726115) (lf 3195245))) (node (node (node (lf 1105927) (lf 878304193461829676) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 8781532962685419290638) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6241820741) (lf 8389615723)) (node (node (lf 10182836931263069306884) (lf 139649520484396) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639541) (lf 8781641055673546145818) (lf 8120639541) (lf 8120639541)) (lf 122610245099679) (lf 3211529)) (node (node (lf 103914654638235) (lf 84671522357256) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341871) (lf 107764756545596) (lf 8523341871) (lf 8523341871)) (lf 9003056068993060733092) (lf 3178821)) (node (node (lf 1008911880453079192) (lf 1146892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035209) (lf 8707854102468317904964) (lf 128107132035209) (lf 128107132035209)) (lf 15906676909) (lf 3375481))) (node (node (node (lf 1122313) (lf 1008922877850550356) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 8560280120191559106574) (lf 103365704188044) (lf 103365704188044)) (lf 122060220809366) (lf 68727732019293)) (node (node (lf 14429642887) (lf 14362935382) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 107762877497376) (lf 1531963) (lf 1531963)) (lf 123710025212113) (lf 3195157)) (node (node (lf 18144022454287) (lf 127552476479496) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806208975238779568160) (lf 122059079008326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1071984270166999206) (lf 3211601)) (node (node (lf 88255274414894044227608580) (lf 8781541968785162420236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1794243) (lf 8781650087062056714310) (lf 1794243) (lf 1794243)) (lf 16040960233) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 7674566188674247294990) (lf 6912598055) (lf 6912598055)) (node (lf 14027448463) (lf 130857722298476) (lf 14027448463) (lf 14027448463)) (lf 2007157)) (node (node (lf 1206980094170578948) (lf 125354526933016) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362444841) (lf 8707601877799440515098) (lf 4362444841) (lf 4362444841)) (lf 1810525) (lf 1720444884832075870)) (node (node (lf 102815008792731) (lf 9371954881531346681884) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570745373) (lf 1343524) (lf 68723570745373) (lf 68723570745373)) (lf 1876069) (lf 3309861)) (node (node (lf 122606218043535) (lf 8781641045777941495816) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111478853765) (lf 129757942218856) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899593) (lf 3375461))) (node (node (node (lf 106501) (lf 1144021517937393688) (lf 106501) (lf 106501)) (node (lf 57727112224777) (lf 1163278) (lf 57727112224777) (lf 57727112224777)) (lf 6107603027) (lf 16443547861)) (node (node (lf 927828394254614662) (lf 123156577386536) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 516135) (lf 8707745992987516633114) (lf 516135) (lf 516135)) (lf 1008927827197329564) (lf 2040033)) (node (node (lf 51131384569883) (lf 6051171642093026263048) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 8191246171619522560036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 125909316706469) (lf 3359035)) (node (node (lf 10625612834976808796184) (lf 8117261023746805940236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8486430125394151096454) (lf 8781641074365243818044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1126030764565946594) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1116999921515298860) (lf 4764803079) (lf 4764803079)) (node (lf 3020201997) (lf 8781541969884674048014) (lf 3020201997) (lf 3020201997)) (lf 134705007206597) (lf 8523833403)) (node (node (lf 2080579607) (lf 125356003328046) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 90170691190816) (lf 3825541145) (lf 3825541145)) (lf 9371954918371161194654) (lf 3195149)) (node (node (lf 121508719730843) (lf 87970057289736) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 127555966140476) (lf 12953575583) (lf 12953575583)) (lf 57731273482311) (lf 3293509)) (node (node (lf 15235063971) (lf 129751768203276) (lf 15235063971) (lf 15235063971)) (node (lf 1044945627757707400) (lf 8781695121958818873412) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438291503) (lf 3473785))) (node (node (node (lf 1188972293469052934) (lf 1117010368419266646) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877763625100) (lf 8781650056275731136526) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1794139) (lf 14020088513050675347516)) (node (node (lf 2214797321) (lf 125359358771296) (lf 2214797321) (lf 2214797321)) (node (lf 104466222637210) (lf 114359947362336) (lf 104466222637210) (lf 104466222637210)) (lf 123710025113761) (lf 3424537)) (node (node (lf 52229017165839) (lf 103363220307976) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559225) (lf 122059750096976) (lf 12953559225) (lf 12953559225)) (lf 1908841) (lf 3342673)) (node (node (lf 125905692565667) (lf 8707800028486463782924) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 129756331606096) (lf 1925259) (lf 1925259)) (lf 1958097) (lf 11275427880))))) (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (node (lf 125905424130181) (lf 130851279847436) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449747535) (lf 8781650092559614853200) (lf 7449747535) (lf 7449747535)) (lf 130857723298000)) (node (node (lf 900812293645844612) (lf 1117018065000661092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 6936696432321592819738) (lf 7449468943) (lf 7449468943)) (lf 6107586587) (lf 139105067180253)) (node (node (lf 828750302635278472) (lf 8264898033328603856920) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 120957017227296) (lf 1548349) (lf 1548349)) (lf 15101206689) (lf 3277083)) (node (node (lf 88521357615255) (lf 8707745983091911983112) (lf 88521357615255) (lf 88521357615255)) (node (lf 581699) (lf 1818718) (lf 581699) (lf 581699)) (lf 1621353597059760168) (lf 3195229))) (node (node (node (lf 1204363) (lf 17047249022) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 7231862345302922264590) (lf 11745419427) (lf 11745419427)) (lf 14966972559) (lf 8389566565)) (node (node (lf 774704907278172292) (lf 13423050780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 167130062766120) (lf 1261594) (lf 167130062766120) (lf 167130062766120)) (lf 68725987057693) (lf 17114587327)) (node (node (lf 8043618172539877081226) (lf 8412670153098246389800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399599773) (lf 130852890460196) (lf 103916399599773) (lf 103916399599773)) (lf 57731139018789) (lf 3244337)) (node (node (lf 8191210140627843104910) (lf 78074720927756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 8560172059089269456956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 3424615))) (node (node (node (lf 4630814725) (lf 963877533244899358) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 103363622961166) (lf 92919941079177) (lf 92919941079177)) (lf 14430134419) (lf 206716307144808)) (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (node (lf 1564839) (lf 8707800036183045177370) (lf 1564839) (lf 1564839)) (lf 69825498701911) (lf 3195139)) (node (node (lf 51129505521677) (lf 8559928836122088685576) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592303) (lf 127554355527716) (lf 4362592303) (lf 4362592303)) (lf 134706081079493) (lf 3277117)) (node (node (lf 88521357631641) (lf 8781370831999322030092) (lf 88521357631641) (lf 88521357631641)) (node (lf 110514274869385) (lf 8560181070686570725444) (lf 110514274869385) (lf 110514274869385)) (lf 1639378441399517228) (lf 3482023))) (node (node (node (lf 11208302727) (lf 963877534721294388) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 8781587005880947834894) (lf 33538124849165) (lf 33538124849165)) (lf 1098999269653364932) (lf 17114816747)) (node (node (lf 10671562903) (lf 138550545711156) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1310752) (lf 12416622745) (lf 12416622745)) (lf 53332690051153) (lf 3162383)) (node (node (lf 846764701413228684) (lf 8707601867903835865096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325167) (lf 1605700) (lf 17114325167) (lf 17114325167)) (lf 128108608643271) (lf 3293511)) (node (node (lf 55528357437477) (lf 7305793435686459179020) (lf 55528357437477) (lf 55528357437477)) (node (lf 876623) (lf 8781587036667273412678) (lf 876623) (lf 876623)) (lf 16040943791) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 12886040640) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 6051225688587089690638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181903) (lf 129757136912476) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 106507) (lf 94568200896536) (lf 106507) (lf 106507)) (node (lf 130854635823270) (lf 8781370839695903424538) (lf 130854635823270) (lf 130854635823270)) (lf 14832853147) (lf 16980484317)) (node (node (lf 828750302635278472) (lf 8264852999531353325596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 130852622024736) (lf 33539064504365) (lf 33539064504365)) (lf 6913024035) (lf 3211553)) (node (node (lf 88521357582479) (lf 8560226073697495678984) (lf 88521357582479) (lf 88521357582479)) (node (lf 1859779) (lf 122060555403356) (lf 1859779) (lf 1859779)) (lf 16712016103) (lf 3162463))) (node (node (node (lf 1597603) (lf 878304192119652376) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 8191093037137563779086) (lf 15503515783) (lf 15503515783)) (lf 184724396580942) (lf 16980582645)) (node (node (lf 1171471) (lf 13423067166) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 130852219371546) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 12839492374438441811996) (lf 2089213)) (node (node (lf 33537319477275) (lf 8486511174787770613804) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557073053) (lf 107763145932836) (lf 106115557073053) (lf 106115557073053)) (lf 107598678076773038304280612) (lf 3391797)) (node (node (lf 35736342749213) (lf 78074720927756) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027664488512300269574) (lf 114361826410556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8255299691) (lf 3309929))) (node (node (node (lf 11074117765) (lf 878300894658461736) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 8191237152325639897102) (lf 128105521160329) (lf 128105521160329)) (lf 6241820755) (lf 136905574121656)) (node (node (lf 5704458259) (lf 125355869110316) (lf 5704458259) (lf 5704458259)) (node (lf 4362543157) (lf 127553684439066) (lf 4362543157) (lf 4362543157)) (lf 69825364418591) (lf 3547567)) (node (node (lf 6241624093) (lf 6936669400828223897608) (lf 6241624093) (lf 6241624093)) (node (lf 4228341791) (lf 8707854084876131860516) (lf 4228341791) (lf 4228341791)) (lf 9003074085041039229124) (lf 3440961)) (node (node (lf 1008894837821505688) (lf 103363488743436) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 128107132035269) (lf 129755526299716) (lf 128107132035269) (lf 128107132035269)) (lf 16980484331) (lf 3473779))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 129751902421006) (lf 130304812884133) (lf 130304812884133)) (lf 122609976631495) (lf 16846119099)) (node (node (lf 14429642899) (lf 125357211287616) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 130852622024736) (lf 12416524441) (lf 12416524441)) (lf 1585320401457348640) (lf 3293455)) (node (node (lf 990895282651873420) (lf 1114120) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592289) (lf 129755526299716) (lf 4362592289) (lf 4362592289)) (lf 127008828350631) (lf 3293515)) (node (node (lf 88255274414894044227608610) (lf 8117459182130410602508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1695939) (lf 129755660517446) (lf 1695939) (lf 1695939)) (lf 131407411994799) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 14362894422) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 84671925010446) (lf 3154452519) (lf 3154452519)) (node (lf 14027448519) (lf 130856782774366) (lf 14027448519) (lf 14027448519)) (lf 2056403)) (node (node (lf 1171595) (lf 13423018008) (lf 1171595) (lf 1171595)) (node (lf 3154485289) (lf 7305649328194964455450) (lf 3154485289) (lf 3154485289)) (lf 14698569883) (lf 139104127525053)) (node (node (lf 85232590957989897477251082) (lf 8264916049926136627228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311925) (lf 107763145932836) (lf 68723839311925) (lf 68723839311925)) (lf 15772475619) (lf 3522851)) (node (node (lf 87421577519247) (lf 127552476479496) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459221259480481796) (lf 127558247841886) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712016101) (lf 3490145))) (node (node (node (lf 73733) (lf 1026927927625547800) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 107761669537806) (lf 2751782921) (lf 2751782921)) (lf 15101206729) (lf 16980549861)) (node (node (lf 81605370723245044522893318) (lf 105564391079976) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134153036562613) (lf 7305793443383040573466) (lf 134153036562613) (lf 134153036562613)) (lf 123709890928797) (lf 2072825)) (node (node (lf 6241361947) (lf 76974940848136) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 8781532974780047196196) (lf 139100905971869) (lf 139100905971869)) (lf 128108474425509) (lf 3473719)) (node (node (lf 53328528777241) (lf 6936669403027247153164) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044231) (lf 129754989428796) (lf 127008023044231) (lf 127008023044231)) (lf 16846266603) (lf 3244397))) (node (node (node (lf 1006706695) (lf 963877534184423468) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 7674737325460087685134) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 7852499029) (lf 8389615707)) (node (node (lf 10182981046451145162756) (lf 98967723868206) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4362543145) (lf 8781695098869074690074) (lf 4362543145) (lf 4362543145)) (lf 140202699612319) (lf 3227913)) (node (node (lf 121506840682651) (lf 8191047997842755108872) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341855) (lf 108864268189756) (lf 8523341855) (lf 8523341855)) (lf 9003074083391570215076) (lf 3195205)) (node (node (lf 1008911880453062808) (lf 120955675049996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1044949476249747652) (lf 8781641078763290329156) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16980484269) (lf 3408249))) (node (node (node (lf 9740061028098481635332) (lf 1008923977362178134) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961380) (lf 8707854072781503954958) (lf 129754989961380) (lf 129754989961380)) (lf 118211594469526) (lf 68727732019261)) (node (node (lf 1253401) (lf 15034024032) (lf 1253401) (lf 1253401)) (node (lf 1414197357364871227) (lf 8560172043696106668064) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15101321437) (lf 3227925)) (node (node (lf 52229017165851) (lf 129751499767816) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691421857) (lf 127556637229126) (lf 106115691421857) (lf 106115691421857)) (lf 1044962122311188646) (lf 3244369)) (node (node (lf 95119098552483) (lf 114358605185036) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925315) (lf 8707908146763358076998) (lf 1925315) (lf 1925315)) (lf 1958125) (lf 10470121500)))) (node (node (node (node (lf 1138823) (lf 15302418532) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 87970459942926) (lf 11342766243) (lf 11342766243)) (node (lf 14966972615) (lf 8781650099156684619868) (lf 14966972615) (lf 14966972615)) (lf 8389599349)) (node (node (lf 1206988890263601156) (lf 139648178307096) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474180087848) (lf 8781388854094412939290) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 68725718605909) (lf 1720444884832075838)) (node (node (lf 120407194837147) (lf 8264916056523206393896) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899919622172) (lf 120957285662756) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 59930162520133) (lf 3457321)) (node (node (lf 122608365592719) (lf 8560289124092278980616) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907571875973) (lf 130857453863016) (lf 125907571875973) (lf 125907571875973)) (lf 16712016073) (lf 3391845))) (node (node (node (lf 2483134469) (lf 783712106397941788) (lf 2483134469) (lf 2483134469)) (node (lf 3825541129) (lf 120955809267726) (lf 3825541129) (lf 3825541129)) (lf 14430150867) (lf 16443547829)) (node (node (lf 927837190347636870) (lf 125355600674856) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1396149973103722518) (lf 8781532969282489057306) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1135030266232520860) (lf 2040001)) (node (node (lf 2214830093) (lf 78074452492296) (lf 2214830093) (lf 2214830093)) (node (lf 9298023808194401697948) (lf 8707755005684329529380) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307766132933) (lf 3391803)) (node (node (lf 10625756950164884652056) (lf 6936696424625011425292) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486466154191170060422) (lf 8781695117560772362300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3162479))) (node (node (node (lf 1543626759) (lf 1135014320024813612) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 114358739402766) (lf 7315234853) (lf 7315234853)) (lf 1098999269653364932) (lf 8255266875)) (node (node (lf 5838675991) (lf 126455514972206) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 8560027928508030550048) (lf 8120639529) (lf 8120639529)) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 103914654638221) (lf 90169080578056) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 129754989428796) (lf 12819325103) (lf 12819325103)) (lf 61029942616135) (lf 3342661)) (node (node (lf 124255955353763) (lf 130851279847436) (lf 124255955353763) (lf 124255955353763)) (node (lf 1044949476249747592) (lf 8781713136357328388164) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13503584176538450182222) (lf 3506553))) (node (node (node (lf 1188972293469052932) (lf 1144031966183538774) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 8707908115977032499214) (lf 1433647) (lf 1433647)) (lf 6376104027) (lf 14020088513050675216444)) (node (node (lf 31338296188937) (lf 126458870415456) (lf 31338296188937) (lf 31338296188937)) (node (lf 137451705696443) (lf 8117504229121800667168) (lf 137451705696443) (lf 137451705696443)) (lf 15101321377) (lf 3490073)) (node (node (lf 52228882915343) (lf 8560136001704948105224) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559201) (lf 127557308317776) (lf 12953559201) (lf 12953559201)) (lf 66527500755045) (lf 3359063)) (node (node (lf 99517413531813) (lf 8781587004781436207116) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398139018) (lf 130855843250256) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 1941737) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p23005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c32582c09501812a26206840308022c1468d817303362a2409a8cc896030f9c13186f50b8e1eec3c886e316e6103c2018b011a6626b43c38a1c9603102c20189fb0f0e2c02699cb7304c60f9c37a85c70f761e443718d450806100468d8173033634cc3c389d293771e1c4dd812f199134ce4e08a89027234ca6a2c40d08062c143c389fe8deb19cc5b9840d081e102c20184010dea298c53384891a891bd65b98673081a100c37a8d678816100c5fd46f588021bd45ff46c98082148c3644d6581ce33aa6b1c4a91ac31c843ba4d5f8f6a1f943ba4cbf84fe0a9237acd1b033a32fa03fc7e50de901f603f800100f9357607b81d4998b319c2918cc49ab70e246ad84ba8c87190c30d4d5b88ba116c6a74d5989b2355e07984768def1f4c37b4d558e061f8c3aa4c5d98ce148c3dd8c5d07251e0e3ed87829aa708841474d25812e136c05e843f1a491c3607e8cc9037a1c0c3f1870c99831a946604d5180ca012404347138e921c4a6a7cd4d07fd32fe24484f70d4a12ec65f84d89a9b16ec2dc861a9a97025c0604d4986e207026a3c015004609ec1074d459a361a9425d8cc1998213625f1cbf517ce10445f14bf5880e10145fa4d438a0610e26a0c24100f534fe27f868c8d571aac26f4d3d86c234ee33282fe9a730e3c30d4d37809202a23a2c7e50e8934d629183969a670fa41f287b30f761f8c3c887030dc6045400180a299930fa41f28cc89a6319ac17f4d2f815202b402782769a5b019463e4d2b817a00540544d11889612b2372c7490dc91e1e1f48d108e231f0438847218fca1e1a144c7350fb61c8414447358e6a0afa694c2330105349e27f86a509be137424880bd1a4b01ac23b4d238f4e1f6c3f84d21892211da68fc0971a1e005405e4d1d8f72318c2554d1b89121a9427b84de9a2702546894d19829212aa68bc38900a215141d24d15812e344e03280bc9a2305140504d0f812e34360b080a89a1700d404f4d0999de1dea683c3e719ed1ebe3d783969a0b027436d86dd0fc61f9438186d5022a002403d4c83806a01ea383c7c10e0d06162768c1081c3045c08c80e119060612346c6a509bd1a16342868d0c35340e03483c7077934062928b2e99ff08ec63a4cfd845a0a3a67dc26519ef33dc04f4cf98cf609ac0a885c7186e02821c0c37b07020b3267bcc370b8d33d660584ed161131ce01a824118e533ce2b483c5077933c633985c699df1e44394478d8efa1e3421783e5095132f60208cbc99db023c01e813f013933ae043808505de042a674c18f03220b32673c21918493396276843499c71e443dd4ce180a60e9a270c2ef021d137627083f109b9337e077847499bb0b9c15b4cdb80f21b9e37387e30da5336616282c103551dc63b883ec99af1d5c3ba4cd5813e334e2178cd18dca1d243be4ccf86c20bf2659c6df00f61b5e3e986d68fdb32cc3f64ccd8fca1ed20d0c2c5058206823a5c74b0fdf1fbc3f64ccb890a05fc08a4cc9818a0452663ccbb013d1d5e3f28756998b32241cb4cc3822a30ec36d4cbd997a0272660c0f3197f10fc23b4cbd872a32ee37287490ebd32e63b287d30dd51cf63f7873c8aef164c11285768eff32cc3bf4cb78c760ae2641c2bf19061c2a65ac14f13791cc615f864d0e6232ce3f787d48e3f1f1c38f474f8e9e1f663ed87d8994f02646534cb18e3e1f1c3ee4caf85c60ada656c5d704f532ae16f862503ca193415781a78e5e1f5a0d1c1a30592069a654c13713691d4636e87e50e1d1b3e36787508dfb1f6c37e4ca786b20bf23e4c7850f531f1c3d446d18da21f24306472f8fd61cba3d1c7ef0f451bfe11685eb0af11b3636686fe994b19ac30d4ca38cb20bda615c66b18550a4e3f7877e85230a4416382928463076c11846f98f821be2650c48f0241327e0758c9d887e11d264dc6150aa1326631c86988ab308a428c85748aa7183c30b84628223154c3088558821304441628108992f0bc464ac6330c9d324e0b080510151324631e854e991f0bbc12a4c8d809e31aa3d7c75d0b0e1b2e36587ae81570254138804f0155322e6338c6919131edc643c7d30eb1321602883a499071f6c39a43bd87160ef2234c09500a202aa230c2eb05de075212bc4610c2611a2129c2530586095a640c2f10c9d31fe179864e98fb025c05f4c7b89fa138263cc22d18ef14442ba4c75807e0974639c09f18e30a8c637c6dd0fca1c92636c097017a02fc043808501e60d941778c2c98d702540554c69870a148c01d83968d93027c36f86c90eb20e5a633c5230b8931963708c638f821e2a630c3850a56011c1cb4c5f8b660ffa62ec7910eb91c763ae87910e39316e0318c59850e02ca62bc49507fd30d601f8c35013f023c04f4c55808e314e11c8c5180ba01ea059c0910165313e023823b0a4e07c2626c087010a312e17782508f0311b4306878118931fac3e547618fc61d82396c2af057e1cb43f78730988f03f40df4c4580c602ca621c24d010d310636d8c3f8fc61b9a61ec103059930ee3f1870298731c143f286e8986f1eec3c886e2986b07c436f871b8fa61c6a619c41d017d30c629285c48f33128c314867e8f2f1e643cb4c2f887611b2616c225059930ae1b18304840f10a406141fb83f6081c01845f18be215ee116857a985308942ba4c2781d611d2612c50b0ac108060fb82010061) (ReplayFast.packedGroup 6 0x1ed629a85410c351e2e04a8d0c8f0f109424484f909b51d6664485c48e6702540b08d368db31d2436c408d812a324a045c08b002a0232145c67b0955085602e8c82841b0afc3068c490e65006e10a801b041902fe04b806d051602fa3a3c48b0c351cee5f1840b081a301a127c24f05991ca615f87530e751c163f2870487470e241d1413d812e12540cd813c8e1f1c3c4df89b70262278a387c70f025a051c55a470f95e604ec543470d84ca273a381c24100f91bd636a86dd8fca1b72355c2ef05991aa61328b5e8d1b0e2402983a4837b00d417640c181822dcc0de840d17710fa63c587c10eb5031e24484bc81832dcc207840d018e03042fe8a70827b1a3409040c1818e2dcc060813c87c719ec2e342a1806a090404f8c6f055103ee01a8d048183031c07d8097080213f40c980c1017a01ac1f182a10bda124423b8c7a87c703ec2008097032602f4035806d0182345406380fb09fa0e040ea810d063f0b04147420798de0a920a2c361060103ee5b980c701f604f6205840d0bfa305a07dc0c716e61034207840101f604a409e84f507c6051404a8d2e828b04a409c8145013212540cd81210246008406580c9040e11dc14684e30d520bfa09ec31f07c604f40a0814f144105161f48145029226c21f4ca2102a2269209ec129012e04f46978139827205140978149137904f624a819b012e048c26f86ab1a6104e609c8151027a26d209cc9c502722a321f1c12907c60fa437a8a23029229e237ac095033634aa1f4c3e9025e052456a43e9962204f454743e387c62c440a889c687c705140a48a0a863f04a424484bd063e330468d431f8282288c3c3819b026a2a3a17ac3e707ca19ec17a42a1818217b426f40fb81f606f62fe80c681ff0e3423b40fb818e2dcc20686f505423074207840d09f629c45778173033603ec131840107d20f9c1f284390e52171c3d987b70fc61f4c381875912f20f541e880ff0006045455740ff87c6306c69a8bd081f71ca41b8826307ce171c3da87b90fca1f0438787250e8e06f43dd82a9063e03fc07d42a196e6103420782a114e10b7638881bc85432dcc2068c1d08022dcc37a82dd033a066c0cf8173081a0f9c13187cb06e21c3448585c70f661ed43f187e50e061c9448a8065009234b413f82a10466020c48bc10b05860a3a48accc912b5242e5b9840d018e1bd40b9819b0f961c3420084f50c0a122433984bb0896098c21c899b18360f445e883e707c63172386c3710e1a2b4a3e5c40d161d0b76206840f14e205cc0cd840d081e2c3c50382dd15a51bd65b9840d081e1f2c37a8a71012a103420080bd0182005413f8c1d18d6096439483e70b8e1ed43f28725161e1eee1b882a48e5319ec60846f58f962dcc206840f07d20f9c37a89b3150633e453c46f596e6103460e87cb16e6103439482630dea281a394c2630802345404b840d07d20f9c33d8b11141626741b880a10dc61e443dd87290b8a0a94154851d04fe08cc11c80c31a8e2d423e5c0c716e61034207840114e21e1e24484f509be349435784ba8deb0f9c2e387bb0f221b8c37a40c796e6103c2018a5f018e2dcc20584030f0e2dcc205840316fa2dcc201840d1706031c20080971a4d1e9e3ed87a68f0f064c5be472b8296053c4fc434d8e921caa168c43f0c35031e5b980c705a10bd668e85c685db090462842d188062eba0b6c7cb0c19031e5b9840b08062df45b9899102da0bd45b982ed142a1e1c201819b018e04bc0a48ac2818f1e1c0cd817304c6100c1f3890b0b8e1ecc3da87b90fc61f943e087030e1e1c943a3837106420c7c206840f0806100415282a9037a09fc69682d1018e254a168c2d101f70d3410b80fb0511242e33d8b7a8f0f103c2018a3b0802344c131840d08060f9c5c187870b8e1ed43f2872506e225b415482410bf22dfa3c3c67b0f0d2416011820e8f0f100c5fc468d804202f2176ca1d16e505b617a8b730816100c1f483e702da30044fd8cf9180905b617a8b73081e100c1f483e702da26b45308cf914c905b65b98403081e0bd44e08371081a10043c38b7308060bd420789c1081a0f9c131816d02e6066c176867b0b8e1ecc3dd87e30f221c0c37189ba85db27e416e8ac282db2dcc20182f51382098c482837104f605b40b886c1122905b6201840d1382298c2008d4b04f60a34131890506e20bb40b684950d1924160a2814913f10bb648a890b122e0e0c0d882ed1209298e1f483e7180633e44ff49c187d20f9c5818aff19f2270250ec40315f90bd65b982f50816100c27b8bfa942b100c2078a3a9323100c5c0478793fa09843c386e30f221ca4152827f1a9605cc0cd82dd158d031e10b840d081e0fa41f2831f06420b441a68115018e0a2237ac3e901410bd65b9840305ea2e0216ec12f06e20fa41f282610f0e1b8c36d86dd0f221f8c3f287290e061c3c15282a9022a045c0de8217069a031c16e828885eb2dcc206840f0816100c20083e704c61bd42e387b30f721f8c3e087030e8e2c0404a899114c6299c50e84891a360dc40b9814119920c7c50a82f502b6049425f802d01961a2c6a749919ace0f9c13185c70f6a1f94392870f0f661f8c381840d0806100454489911a3605cc0cd814106e21004152827f1a5a06f466480fd12a526461b88401054a09fc6968991160a05cc0cd8ac9025e)) (q (ReplayFast.packedGroup 6 0x379601c8d6f1bc71f346f0c6d90ef937366e683b0997b00d465e4ddf8d1e12ea6eec7650eed376e6b084ae9bb3338c3bd84309baf171461b809e9bab1f346e9ccd1013d374624187389b9f00f404f4dcd8b0231426e5c2a3016a372661f87229b8f0e2c28a851100620efc1de841f1361371627b84be9b87107c64f4d4f8716353a6e0c41f077933161c28cc49b7f30fc6d74dbd878a345a6ddc3df121536e633283008e6f097c2d387371b1536de36c807a833b067405e4db5801201da39bcce30e6d36ce28a822703bd36c6023852b073136be031840f01610fb63b283ec9a6f0f4c69b4dad9a260d946964dab884e067c6894d4f8842353a6d4c287016934f60928d3d02411f462118069077a1f441dd4c59882a31626d3c15b0151369616a86489b470b2c1474da18eb61d7c37c86d91b3b367406b4d9f897e12f431c86610c35367600480789aff03146bf4d9b8f8631760228c5c9b33109c0cd8d129b2f10fc2314d958aa616f229cc5390a8e186a6c9c05d006e288c6008d689b2305d420a80b51b1f17846c6c7910ddd35d602b8d749acb00dc02b8d690daa1b4c3828c3f1ae914666b28084845308a428c81de9b1714ac1274d8981e611e2127c5a70b890926124824e9b0f1b746764d8588221c5a6c1cd270145301e2748c069b03122425d47438daa1b7450e460d8e8618326bfc177090a045265ec13f197a35a26bec06b00da0b32511c40d14452df6241817516fa04526bdc023042135e638886ec9aef01cc1664d73882635ca6bac175199202c26b9c17d016135c62d98aff81322bfa6b7c23d18a135b602b80789ad7349c04e4d6981fa01e23f1c4210fc5359e02480a89abb09c46a3c04f014d351665d8a669a7f027437c86e09a77097404f47cb82fe1f2a69bc53f1365349669289b49a6b0bac1284d33882605fc05a41458cca0512698c193084e3452697c429017e33a468a4d2b80820974293809f1a4f32ec1cb4d258dd21b7404f4d1d818a04cc3df4d1b8e8e186c2db83fe9a1b0e241ff4d058d1e1762679c61908e9338654686e700ed31ee2098c7a99bf00ac1074c938a961a3210acc930429332e68586f51905330e29c854707361d1c26085d107fd125e24b861a9983142c10c85610c5a14be3d2879f0a5d32f637a809c9943097462a8c938dea342a642c14d08aa1f3a63dc17f016131be2148d128b631d242d84c6d8dba028a5fcc04d17f1317622a839498af190415b4c4980a6152c1d447a186c619ac35647698a5e1e843b447158f521c52622c0bd00d60b3261ec71b0dbe028a546c415151930ce120807b0f860e52603c47f095130160828c3c9807149c1cb4c018ec21b4a561c04515852fee22180cc97f30f1c5fac06901092f8e0628137022903c607680f100612e0e61f80b096fb1c1c37680b096bf031408a4b118316049417f8d3b0c2e183c23284c0960b19cc2e447eb8a3e1faa581c56907712c06334861a95ff109462b4af387462b5631e85509593010c0fa80d90a3a112c1d44ac786d63572561c5c51912299a547c05101512a3602b8c588a6f077429b4a8982da1e92543c1db00611fce3a187f2950705340504a798b8e0fac25547c78a7a153430d4729892a1f1a0c0c1810e51299e22a839894cb013403483c7010d298e61d8483022a004438b4a618906031408c4a238abe0ec2510c60d0e860bda50ec0350139285624287ca939f015c05849c784ca342a2b2c421077514de29b85650a35270602b80b2937f108c03780c28fd7076438a47e9850e26d23f2c0090161178e2d382870bc51f8e2b483bc8ed701bc3b547db884601bc05e47d380ae1b6c61f80b281c3024c07047af870a1eba3e8c06518d91f3e0478cbc8f9700f43e547cd880610c2386c2630e191b261c286c88f8f109469f47bf8126332a3d8c64108c90e561c2839487330e141cc4393870a0e4a1cbc385072d04660498118822f024c08b43ad870e0eb21d8c387076104560498114816b024405a40b7812202da058c09101610ebe1c383ae813b023c04e40a1811e0282051c08f01451cee3d8873a827b109c09e47b188062fd23b5c42119e51d4e2128d1a8d8f1d4c36347438ea61d0a380c7530e011d263ed876a8e6b1f6c39a47098e921c2237dc7490df51bc63a486f08e731f9439c40138fca004a38cc7e50e3107663e381d88f431f1c3d0416d8fd605b23d6c7eb0fd11e7e3f5879e8e7f1fac39f478f8fa61eb23b2c7d30ec91c5e3f187168d8b1f8c362476f8fc61efa3b6c7e30f1d18363e8860c8ed71f3430647698f9e18322d8c7b10b610fb63b683ec8e731dac1f647378ede0fb238bc76907d90afe39c82be8e2b1cdc15f41d98e2a0762363c71703b1004e36380128d8b1b1400949bb82a602a24dac40f012231124d9c04d074926c62238cde934b0e24670499181323282091c0990245049604c8124824f026409343c187160f021dcc38b077102ee04b80ba8187025c061412181320482056c0950159029e04a80a6877f0e2c1df43bb87160eea28dc38f0a350e861c483a087530e241d443a787120e9a1d2c389074902f604b80bc92a7025c61940a9812a02a23e0c3890f8102fe21480be922b107468a490b871232123e5c08f0266031466180a28f871d5c36a47c180a611742a683a88f6f10841ff4747891a1d1a3c8c7910f85) (q (ReplayFast.packedGroup 6 0xdd631985a2859f0b3c1ba430381320bf418182c10c4b183c32742af8c4a0aba15ac63b05693c9e0b18d3e9aef18946bb4f238ca61a826c3c35f0609005e04a801713a91d3e30f874e9a7f1a4c25f4caf9b0e1dd2407c65d0d411ff60be8acc8e8700d402b874300f51fde1308b58803f18d400f473580be018439a43fd8972154c64c401f85d2193a00bc097147a3c8c3fb83fd002e0ccc19b832d1002203c132825d053a2e2c58e87fd040a176200bcf231a7e025400b801f16b23c9c12c8caf01061ff44b7803500ae028c36d8c3f04f631641208b8d0bea2e22793c261100132be04a81ff04e9051e3208cae825b04b4545813b160d04b6096814715953c96099813f15153c8e04c8f2182662a9a78fc6d700ed3c7678e8a1f02ee29aa78ec17f02ea2c2278dc265171534fe04a89d501322a9c15580f7007a03140998d3f01a93a561c5838d1d29206e40e881b00613c663198c7e832b1a9c0ca84de997332e45114f17816a372415242d785460b5c1524f1584b61eea789c1651df93c460ad80a69d2709840a880a08a5b14b474986489e1f02142d080829a7700fc69d4f0d8812015c1208c829e17386c1ee4f07891210647834f09847209741544f0789ea137a782c25b1d813c0e54682871e0139ae61f8e6a9d13104c7444f019b920a8a77ec04f1df93bfe027826d18d53bf613680a69df7050c6234ef980da0a3a76ec05d1db93bde27e84389dbb3b743e64ef585ce0aca779c1df00613bc603480869ddf018c5114d619ac212aa776c59902213bae30784649bdb37b4216417980be05e40584b83970601e2482c01512093ba60118559077935be01c8d6e9dcf105c1e58ee580d20ef2771c1731dc303dc27281d49dbf102402b84311dbb378403d4c83886237846414edb80ca254a628c04918d5300602e8c511802288a76ccc710141061e0ad8d66819303240c381209daf057c0534549848e076c105453b8a9214ec30d4ed5884e02f2769ccd31c4d3b46273840508653b3e173810c9d9b0864765c50b0ac5373601d87750ee61ddc3ab87610dae37341cb4ec9880e10ca1d7c40f075d1da62d385af0ed13b1e3f886a09d8b396c6364ec384e602b2760c37105513afe032851912293af6241813102290a2e0a484e908fe0a2a75dc03b07293ae61e989b289b7142c29185ab151230921d7c761187e018c1d780b108d6136a75bc3f90b9e130275ac05d07613ace27a84389d63099404f4eaf84ca341a756c75d19c6170a755c0f308e93aa61e183a29d4f02141dd8ea581d633aa751c63908c53a860c987da9d3f09646354ddf891213dc6ef4c6598ca028274ec0e3185d35de16a864a80e301c46bb4dfd82b637f265ec05719793a6e02883a89bf337e403c47798ef210ba3dbc38b0f6d1cc62c282370e613a666f0807c9d2f01bc21183ba960710845814e9581d611da749c79f0fad35ee00a8d7a805700ac1084e9189d610ba747c5a104a53a3602683a89d17103c1d74e8982fe273a743c14b01393a1620e80bc9d0705840564e818c46192a518ce81144e28c42918a329d033a04293852b14fd3a06529852514a139fe0b280a69b8311dc6e084749cfb1f1c73dc053075139e602b8b8300f509ae5ce826b16b939de0b183409ceb098c12f8b1481cb03a407280309ce700ec03c4e718082027a737c4090165336e02b8cdb016539b60b18693098539ae3b984309cd3011463647078e0e1de2733c6dd0eea10c2699c23b055a07d2636c523072d000e6998e4b0dd2000c6364d6b808235aa732c0631c1d398e07780309cc3190415c439f8fde1e4a104c209073e044272fc4090169397620484309cb7335c2184e59808a0e5272bc431008a388a72ac2410476259a6d2c6251b491f9e39e87e69ca7010466383949ca3015c03d4e4f80e20ef2619c03b186516562ca864e9c9b0a946e489b49c9734cc3dfcc390f7d39262d384070e2d136e0b984da9c8f05347138c6598ca12a2722cde91c871dd43ab8c5c9c8311fc20287389c7f018c1d84e3d86ca0a3a6b2c12b1ac936461438d909bf701046fd4e3b883a10e271cc019015138de0ab8990875f018c1d74e35809a0f1c3e84e3394c2036418884ac97c7120c5f14e3188523452717c3cb087138b61ca8e2b87d212a2714c18901792c4658881209c4f00f40a6809c9c4b01741d74e2399ae0e526bac04101391bce07e812b018a035c3798c3f187635d2710c4291a59320610c85810489168e2d18c809c3f17ac3cdc22d0ae91c0608084f10e021e6a331c031044e0b320d8c0dd03620402330c6610cc60ffa1aac3550d3d387600a802304250a3614681911a951f8e1e680690fc512f60b084bc9baf00fc2928dd686030d641804e1b80de108c63e4e198ca61a7a70bc34b06e9385619b8cdc8e9f0b6c325874f06e9384e6348c8b190e38461f387770861383e2048e0d886237bc0594e0b891210941ff4e09807e09a404f4e07880e10c21f6c38707d9380e2af8e029c0b38045114e038b0e1b2c3b34e019bba1f323d3c3690d59182e3d387830ac2182c2364dff82ae37f624784bc9ad300dc6b44dfb828e02726fccde1085d2e0e5c186d29bef109c0c980bc9beb18642de4df38b6e16d422e8df188b6186a6f7c6f10ef937b638b87729bd705d40584de989da10ba1f6ca230b4e0fb26f3c7730859) (ReplayFast.packedGroup 6 0xaac7c94dc5971625bc6e286fb8df62e126e2cf1316b2098c70985f91711354602e8d5095bf024c56f4da38912371253cc5a70b8d1b16131867b029229e2067c0cf0d8914be285852f0ac11e960b687a519cd35463e68cb18eee1b5c6b446d18da21f52060c0c116f1227613f87ba818322744ea80c117152b7e2418e48922f05cc6aa40c181822b9a480c2c91b4523f61ae832f07051466295852315bd0b9e18b81a6818301941c88fd11faa3c3c060890105ce3f7c3be871301ee019448b80f71a2634b428c827f010223f2480ce910862100c5f548fd8afa012403a87750ef61df43ab8cef0e2631843dd8fdb1fb2029c2cc8fc50a12096447e88bd0b22167c16b852911fe24046408cb10c910306787806501820b9e16482cb01ce31bc14780ba81830e447e8824d1aa23c3c7ea82e701823f5c7efc2c102153f5e218877d0e2603dc0328fd7122f10a46b38fdb122e02ea7eec2c302153f6e0948173034a06fc0ad8fc49faf34b408582c30bf20a3a787c3911fa201240328f0e9fab0e447e8804900ca109c6d5819d0a323f540408fd707ce100c06082e716761d66023852b04be1d62173c26d02160b9c2cc801a9faf10c43ba875718c23f5c58e4fd99ace05945964fd7884e146403280491b5606747ea808108621664696827f0ef633bc3dd810b05ce006c1368b589fab09240414fd187ae3f427e9c0451d893f4628c84290c0d3f3e62e8c0e9f9b01246b38c6b1f97059413b4d09886234241514fc98f9a195e66b8f74850b0b1c0d2420d850a195c1064fc78496091c1664fc381ce0b323ddc2630f753ef63b08a22950b05dc7de48ef8282352244eca8513aa108c69680490fa20f347e18b0d0722044460c8b49008e08ec29388bf072e0204110825105d6321c44e88ef0eee06ec21a4fc397122c74291804704be3b141f387589c233184023852b04be321c70887589f83169c3ac4a8593aa2a145c54aed9afe359c0ad8ad0950b3f042118d991a2605cc1c58519079a012c04b8fc71f861d746718aed150a3554574848918d60ffc12c85a518cd3f1e7e38755190e30ec3bb843119922a9a7e3ce6917113f062118d1302e614641e68fc09f8b13ac67a4fc19f822b9a7e1ce6916153f067e08c870eee3a445c34fc1808a31746368c0d18263c4c2758e911ace2ed43be81290e2635227dfc35f051d3ef60978d489f770d9c1ad86c287c7098c1f14021884e066c01081269f7326c40184b5f82562d7a7dac4831f693ede13f8e1a9f6b04c42544737870a1cda7d9c093090637a47d8ce490ee53ebe0ad848f09813eb60ac82769f57050c22a8c069f53123c0914f9581263e522a1c5430c353e9e295825f0b8938f63ed8e3d1c353e961ae83828a33019402485191a253e8e0ac81a49f43019403783dc99bf006466f4f9f81fa01f20cec06b03393e7675b85d89c5711547158c5c9f333e645934d5598ba35545f14c1f880e101460f4f9b980a022a7ccc26716c132ee65d8c5c9ba7374c2184f978806373602e8dcc9f2b121438b4f9381fa35a400480d49f2301745114117890a05dc08b4f8f89da13ac5c74f8d884e3e2e0cd80bc9323055c0c489910043008405e4c3d8496020a24cc04104ba30f462744978932125a7c4c3951f0f335c21a4f8587f217627c1c3e107793e0621381931a953dfe30786150aa931166748c449efb03cc1664f7b867a04741a14f798a4e3d927bbc0e7021534ce0218d3296fb04c45be4a638126298a6ebc4031bd11f2e24287ca99f309a46eb42d5811e33e20d3c2d5034d0ff619b83fc832b13fc0ca4e87808a3a1a379c0370de53dd60238c02990b0e146424a67808a299a157c2d5055d152602585489c7f0d2c791480f881e38fa1a8c351101d3dce20b8e2e9d9b160476645958c661652736c5051cd90a36214828c8e5306343944a61826e2982673c58119cd1d663ac8396828f0cb40a34f7180a20e8a730c2e71cc1385631d8e148a6f16e429b4f6f872e3db666b8e5c9ed73da42184c438096310a3dbc48f0f6d3da666b83969ecf123c0ab84be9e9b1a5c7a64f65872e3d8e66b8e069ec309340454f5f8b4e17827aec4170796350a2c6c5110b1a30a26a2c0411a8a389a4d2c54513491f3e1c287ce9eb701440534f5981fa03527abc129151d3d561e389b29ea70f444d94f51891a14e2739c05d1ce53d3e2018eb49b17097c6c54f4d891e05742604e4784e631aa65cc47f1c8d316e031840f1972316a7a5c28718e932ee65d8a828f5f157c3d74cc9825633227a4c41707751c1e74887071afd3d1e1438e4a9e8b09dc2344ea7809201a420b83cb1d4d3d0e20f83fe8cbb04841f880bc89a319742684e91880a3a427a0c0571ae53cfe23f84aa9e7b09943644f3b87fe34e61c68d389e7309043af8c689aff04ac6bf4f3784e2176237dc4ed0076115407e81430f1a1b6437d8d9c9e6b1c8466684a907d6171238dc71b0e4d3cce1e78f318a8a1a320dec035037a1bd475847798952101463187789e5f01341e383a29def10246f44db7882602c23afcdb70ebd245621f84728397019448a804d07a238ec0e580849b0b11fc6c247f384ba028a34fc4191ded19761a8865d05ee1fcc34f41a7855e069c6d24a87871601cc543470f81d6042a09cc1390e1d3cb62648e9c9e5718842c28f2985be19222d1c2e11d01)))) (q (q (ReplayFast.packedGroup 6 0x391422a83e51c59407e2018e44a03b0124723501b82ca2a3a80cc0fd111923c601b88e984823b72472c8e511d20c4447850179b921eea80ac3eb09593f6601a8dd29bcf30fc6f34dbf9b7e1b6a779c3c52029008624a8020814f09cc0534cd7818a2df22b5c06f08460e2c04b8cd7077a26c42b58ef29c1309a47048c37986e093a7dcc06f08460e2c04b8fb8847b08f403e4fb999ae3ba47dc4e49800e00347244b058a3a2c1425d43a78a3a112c1d344af829212ba7c5c06f08463e2a7dec3c51e6137d623a86171be9145e28b85749d5f2b7c3b947679d5e3f640008fbd0f65177e2ef8766996f093c6718cb69bcf13b46f34c3d89da30f462e4f5189163d4280ac53f0741404e01c901287db10341f65013847a3002257c67b095d3afe0558bce8397072c75f501182b22ea2807c5d7097d33466688e069eef020c1618f769d7f01341e88ebea01b00fc6e9500b90a607a442d4d5f84d22c5a4e5c03d0086272a24fcd5f049d0e4e24f83928f1f1e3c3bb419d884e06727bcc0471ef13d8e7b18c60956b04cc55a489d831e22725ddc14d177540261338b1c9f3b010436e8757013a0e5c1ca81291f393cee34a8f3a8bbf1e442ef415d8d2e0572803c69302b917462e884ba9dc303447294ebd88aa303a6aac2c302191f960ba87e51d7912a662e875b18c61be422a8d55018a12a40b98ee101ad3d2603483cb1e913e7628e844b1f393f761658fdca00b32145c24cbb99762e12801c403085d29f653e87e314b5400606584649fff198c11582cc9777052c5dd4ffd8eae3fee0688394875f106427a83ae9ff31c640f64ff7880e29f2063c4f5018d3fd60ba8ebc9fe70f341dd4f879f0e0e5a2ecc6970bb13fc661f89c09fdf1a5c7ce46778cee171a612c17d1b5d1f264078e8b1b5e26d410e8c250f923cb27f6cced15cd3bc61e58ef09bf73bdc6688dfa9fd701042048ec5171132be6578e06988b0a3405f842918893f065918fc09f2f3e5c3e64fe99c861e4465bc77b1c0d172629585c886770d0465b833a99bb18fc66e4fe798c612b21dfc069077d3f9628184be9707015c5c14b238a56148c5914fe38b4e170a7d8cfb11c0d3f862048e5d1bde02d21d7c489075d3f5e0208f3f8812374a757c5231f81125e24b81269513196c5444e238896360671184309a5f0f544b74cd780de0eea0aec48f02ba12fa664c4f51b0131b6099809c987b335c7644b3f880e374a44ec065187a012c6988fd68df713a479f40c181822de2070c25d04ca2d22060cc6d113a03042fc8f1b035a0104057809f1ba6394c6ea86e30db61b741f28407080a112c6778c3b0eea30745f88c17086a3abc0378d3109ca128c33986fb1336304413f8b3f09860a9416b82a3177204a40ab830d06da08dc0708ad2997f019461e8d2e913b03045c5804104ca374c75786731ca63ac436e8775086a128c272844b080a22745838d81161122760608b8b008209946e98eaf1ca63ac436e8775086a10147038dd50db630ec3718cef1fc219cc25184e50896305c6088bf1098632fc44e8cc915a522760cd815d137e22745dc4fe18bf231b265fc173036632fc4df4c6d818201045c58eb10dbe321c6368b889fb730642938b489fb3169c63347af8a4601043d74fa982ae3ea27e7c37f02aa07420ecc21b03b1033e06780789f3709046004f95871e0774018464d85c2193276bc2b105990e7e350839f09dd31c66388eb09c87101c7af4e1380823b1259fc16309851da612e8b3e8b5b16b43b44cc1809e3b5a48bc06f08460ef4479ce1b045a38f232ec65d137503060608b78882310447ca46fb884e064c06140c1818227547ec86fb11e6013c70948f399823e6c03a8d0f13760e4412b88f31d421f6c48b8acc91e70e441ec845511e533066878b848df7330400a804f0cba1bec60e8e070eea1d5c75d8fcf08963a0c73682768df737dc21480bd18fa05cc13f86fb1aaa2b4237dcfdb0df5330666089bb1c86139c768877515a21c842544e439a1e303a660cd0f1982303c60e8e431c0d330660a8ea10bb633045f743e998ba0fa42544fdf84ee3a0a32ec015003206240a9865c8df7305420284310ef633bc37d82a29fb709647418b928953120c22a81370951330601d8edd0f9a08e46604fd9818227544b78fd91a623e6c5c34fd98e662e127cdce431da13b5e1368ed68493098c33d85ca8323108c1de87db0ad606440c782491f353c3e2af85869ce7017401d807b1c4a0ec473980df1e1d3f5e04b838b0846386c3ed819119d2198c1168fd593620f0261ec04b020a30f27e8c22104a13f166af85ca818303045bc45c9872e32242e44eb58ce6130a6d0c5a7081a1c5a3c0c5a7081a1ce2229c453089a1e02106c03b01fa317422a81431b410306060820d13a9396e72d8c6099e3056c24780a719e21302660c05d080600ec3ba87730eee3e5c3ab87610dae3aec1cb8eb5198201ea7c9c455160d08361068ae69e1f30bc3e48ce699e30964678420d841a2e2c709ce1116391bee11c8b48841b25bc10686fa9b8b098c760420d9b8a08347038b8c8557077428d420d9b8a2e2c4b787750ef61dcc3bb8ccd00fe1d5c67786d700760e5c28f851d1d7618b4789838501fa35a422882ab00fa001c02c805b04b208fc5c68b590b4e39243dd820d0b8d0aae07e807d0466013c053801b0252) (q (ReplayFast.packedGroup 6 0x13479d4ee384be08e478140779dc601da4f0c9e11a762cb2731cdaf1bde1f326e0c5531d35358e1208ede822b045437448ff8abe23fa6adc41909220ffa679cf9d0ee91f3e27b87ce8eff090478146e7888e06922b8c0571e7101ce0398571077910b66b1842c8c4710a4311410b80ae39443738c5881cb03940854623896e12d425c8d5a899f3b6c67943658c46133c3bf864a82030d947e140df81be0402667c11d199d0ba631a82e9057103d607a8e629b7310fc6e04329865236e2821cd5d0a9631246f984b91e6d3f2e22590429f3711a47e58a8e8ee3169c20a87709f0701bc2118f828fa71f4c6854ec7851e352a724c0351f3530de61b8d0a8e6b0a1c20a80b28cb7018c05940b5880e1ecc3b787bd069a30fc14384f918b202d415282d70696392426687350cb63b1a83cc407187e0a1c27c8c59016a0a9416b86530696392426687351d8d41de031903e8fcf0bdc3f3867ea0eb129c33f50738786242a75acfb718e5230646188c10afe22fa663c15f151d23b60af827691cf239c18488ec87331b8c1cc8ce308963ad42e543998082331c1cc45518b9a1542457c1ef115d32a607089d4938b275c12e8b1e937b04b465489bd0256271255ac427156932d60258cb49d9f0204767507188122e0a654c143195135b62048d6ca0cf0fec1fa80309d0b123c24580cc9cff012473f4cb5848e246255ac06d01790e7e32984cb06ae0e7a506c4cb06ae3c8a05dc065017527963f7835084d709ac506826313c926de323891d8fda0d4248dcf8f160d24660ed820e921f243c48c814d1569246648789b6899f133c74e4911877e0eec2108558921f052c09a8cb4921b24344878919099e2472487c4cb0992246a486c90f121a131c48844a580da3a12111c4a51761087e111821ea077013c0544fe78f9a37747454f3ba076419a78ec3c31d5212dc21c4ef78bda0a3a2e8cdf30ba23a6a6b9cc411ae5349e01d8d271a1539f62048175016230fc3b98ef69bb705f46d446ab8852019405f8085010e111c07486aa885f10243aa8c87187e1d843bb8daf1d1613242174d0183fe0ad210fc21f00611f3e244868f1bbe12fc22581290f9d0a56110829499371f1c73e861b0c82084a62fc0970852317a254c13709511ff62768ddb1bd111e62048175086237bc6d741f58fb602f4035847883df3c7454587fd142d01de01c8076800b07d400281ee96270e2c1c483dc95ef34045e64adb95b62bda28ac60f1935077e28a81de8c2b186430a849a95f33f9c3dc45198722146456d8b128b93011c2e44ae187163cea56dcadb15c2149c57c4f3b882e0ffa56dc5230a4a2b6a1dbc9b100620edc07a84789cf305fc73c4f3980763ce23f2c4090fca3bda343cdaf1bde400a2e7c6870b9e3cea837c1291eb541b60319064a0d7347461c8e88893f127c7644df980ba37e2704c52b1c1119f632c867d0fce0be2173c58503d20b9a15ac2e505690dde1108376a0d30b941664ca3869e328a087c2c30596043a833c069078e01345fc8087193e16341df4ad5809a2b52832cd731bde3a42629c03918a53c7e02683c700d20222636c23904822d1a4b0c23b12c11aa613086a891fb00f463647b7839223f22f1c0990f6d13e620a85e2897b13e425e41d98a1e076226dc52909b5330e1c48cc281f7024c07d4d9d806e36726cfc3f91b3d30d611c80351a7630d436f800b1e3d418e77380490b263bc2830c63d08c5379e2018de70fd112f624484bc8f9330fc3b087c89b430e1c6d0505f8dba1dd421a4dd5808237523c7c23b0f9a14943c78f0e988701a46214d1787a6345a82ec0ab01811f963ba87e50ee5195e32b84309f0f011c2938f86a0b700e411c807aa0b301448114d6d886237846b6505784723b726fcc4031bf1415612f81f0a0a717544855051850e33fa827c6190c22118a6d4c4151b510b7616e86eca09b393c64e4991883a26421c9c5230b4e0e1466687570e720e4c7f14ec588123b140008e0e89530114254476984ca1da2825c55f0b4e10342f05049888e0a3a7edcb231fb5357e4f48d5f179d411e30c8c269e030d9414a437786ca3df219dc2c106ee0d7c19d40b39e0202ca70fc17f17c630e46d74cf39d2e01bc20e83bd0fb6254c0798cf31c3d17be2f7822d0a2d2b567aa83c700d2371c56a504582b62a3a821c51d1d35033e01b80ce8aa3144c2a845f3884a1a942f94f43892a02641c58f42a08309cc73f47e58e0a30fc3f2503f987e316281ecdf31a1940ee20f8069077a1634043503999de0a9281bc3d10d3d40d600a807318ee0e92819c3d11d6504f60ac813ca0633e340cd802100da3efc6a5502f8b4e0f8a759c4191d653d3e0cd84de8d8b13b46f487750e4233343624ad59eaa2b547974edb8fb638ec2698e9681ff13d4244819d012e3b6c2f685e709b203fc70540a3806a028a77ec1591df9365e0ba8dae8c6718cc6cb47a58a161e924f1c54b1ea503a607380e9017926de4f18137136d35561658d5497f703b408d8bfa9c030e24705444798fa0d9405e40ef888e03bc0664db780ae36da67cce011e9d09a601f826919f20f9c6e9502d80de108c1de41158e0a0452815ce071bde2a32761c15f1d8531d611c8c74a05316cc705502784a2020a812c1531acd408e29f83c5074940862738cb89c8b09bc19e429f9b920a7a716c4ed008a) (ReplayFast.packedGroup 6 0xdec1bf830108f602f426f829504d6037c5d9837510fe21dc265884681bf168466d83ef01b60bac1fa86b508f6137c13585fd06f6009405e8295039e06ac30186bf06020dfc0d6842b071e0e2c2bb838901be0c3c25390a310ad0c3e180837f05d606b4215837506ee051c1878ff304f50c3e187885281bf007412c86a9062631ac4ec882f01be21b223dc0db05d60dfc0d5812507ea00740e480a9097e21aa239c38d071603cc23d412587ea00b409381c9024906ae06d837f06f606ac17f43558fda0d52135c38d071611ca0d5ccdb01b60dfc0d586b50d7e180c2d0838f071615dc1c4801d071a183c2a784f313761774239827b10f621f442b88790afe09aa2eec3f507de063426f44f381b60dec1bf82fc894f21ec43f887710fa218c43c88470bba15fc2658c228357168466d860301b61afc180837b0bfa354c0d54301871e0e2430e861f0c4e153c44341ab87de0fd406d86b508d613641bf86bf05d606b466d860308560e3c1c5857707120e341ba8bb306ee06ac775830086ef0fd425d8c0b0cf630521bac0df107a131c41a40df86ea037c3ea87df0fde1e5c1bb8881110a2194329835486ef131c26484f31096129c0e4884086eb2224263888283570e240d5815704ad0bc641c883d106a0ddc41d41ab9af2336a06fc2e10c95036e0d68cdb0bfa10ac1c7838d004a075406d86c306d2037c2628df70d46063414a861b0c3a0c1417883751046192c3ef879709e2207206fccdb0bfa06b406d86c303aa210c40b83ef0872180c2d0838f07121e843d3860f0a9e06ac178837501be187c313888686eb0b8416c887081bf06b417880df0c96208a06fc1ad07120e2c3ef86cd01be0d8603a83dc85e320c441d882f10560c343a741ab84423bda06dccdb07de10e42d083f707ea0e3c1c6838b05e20dd435884bb06c219c430d863501b60b240ca84770c8e2054017801d004a00b4413863f1035036e1f78439162607540eb86030856036c0d5902502aa423c13a880281b701d40ea81ad048e3f1c7be80db0c49191e419887301a6219a31fc4c70946302a312c02f003a00940168811104e1fd440d881705b2131c38041ab87ea0e3401283ef071609447e882cb18fa11dc26c81aa86c307540eb8361023a0c14178862486ef187c1c7838906ee1fc43ec86471aee15fc4168837040a18fc2aa43778ca628344148355105621141bb85db1066131c34e43558bba0d5270cc02f003a00940168e1899b7168466d4e199022206c0dd87f49aaf32a4401484584423c022d0c5a11025210e1c6838b1aad15ee0408b12857b0e3c1c582bd042e08642f888091042209c2bd85db1c3117c61c7838b042e086440485f110410c46422831110853bde1b38ef69a7f058c69f427384e63fba6adc38d1ab53aae27b8f26922301a44884e29883a38a2716c3d1211911162228eaa80e7108403940ff883a03fa398c23f0e61136e2d384da9a67414c2344851828638b2427c0371eb11e061c3878083d7096c69941e583ca214442781eb1099428e101811088bf18e41c4838d08bd165e1c783890c62165c2a75091815209ea805c583104121ae48787f883cf0e3c1c585eb0af5079680581e503ce21aa739d091146d37266e482a699b70e241c590a28b07160c3ff4cd388e6205a2c1c583104521be66980a090bf1c542b04855806a336a379c4550de50c3e1878855063621ba187c30f0622217a673c01d18d60cbc0544181846e08fc01d8f6d072a0e5c03184090f9a33e470787730eee339c1418c3f0ec21b5c73987ab0302273a007c00f03d9428e1eb8812a14308cc07b8082a13f115472b43d987120e2c1ec8812a13b0904085509b84ca0a1c69250998abe2082830c15f015138ce09a8e329fe70e2400e878b04ad38ce0228e329af30fd41c4838d04ae119431c8fe49a9301a47f94491809a12444d990610745102e205806302fa02c46bc8d489867015c6194c7184ca1cd4143800118e135ce6b98cec96070f1458150758c3e194c83a41c986ba07241c1509784da3d6a7a7c495084e3d3a84ac35d06b6352a680c61f0c95326625c8c98865304741b08328999f0cd46804327864e333a849c2eb0705069e0f581a69f4b122425f4e679cce0282038c071078135f66be80c29b1f011c6c04599886e16641eb460983423e92133c03f04ce027a299ca8d050e10546c745318a62182429949e59646233a3c9c9e50f2542461438b70a11f09646288ca8a11b01341d1508b87e210e266ac40919a934fe2828d3ea113334c69d50878d5a1b0a6e3cf2f08b611747aa8069078e01341fd848d1b8e186a842c5e90d85420e6698eb0a10330fc2d38717001a31622bcc47d1fc908be2bc86ff045e254a2efc55f0bbe3e427a8cf511f0931063e187028f6b3ac428dcc4118b10e86245848d0f6a0e8422e851a986b097461a451b87e20fe43a385670a36008c1de4d4d8e8e116c6a68d0c83530b1416081a88d130b8c17582108d031a043448d388b870fac2e1507f847200e40854fef82ca3fba719c0c50906115462e87550eb630ec37c8c631c6541f616382c104a93aae26a8eaa8b27164c614474f868e1d3a793c4891e4d41ee273847f1bd93f0e24a81208ef3139c23f8778899f0f0c26746e584ca093c3d987bd187e1b9462c80011d613b4e2738ed29e7701a41e680889e73))) (q (ReplayFast.packedGroup 6 0x1ddc3ab86d7072e0e5403d81e3019d0c26587901316150c0635284e285e300ec17842f99ed63604316852e85e3100c173c4551b01077664985f507bd006e107801b03ba190430d42e395e626ca168c63d05a10b7e7a48ee71ea638b42c68c9f1e3d0b6e2d38532858f1ccc3838ad8857b1c146bf42b59bde376a0f4c40303d21f32157c23b1caa148c4b1429d882e0f0c1dd903507710a4e497892d0b02247a135c0351966028a123c2631651091673989b4816b169c05a85c48447030453742058806400c0f4cddd0761079601d8d6c836f03f458641ab83023b720a2c159014d04e61318b58810309844f6402f80823492016cdb119123e9a012c659068a0be200ec01d0d72020200ec081003a1a0c3458d38803b020400e813918d602a419c83f5005e0e3401283ef005a0e2c40d85d70d6e208c3578145101606ac6bb866506521f5464c87fb09be0a4c40a8f2d19a5051609c8081003a02a463586af104e06dc40883390d6e208c2eb802f005a009440d863b1c2a07a434c87f5102a194412385a28273088c09c8081071e0e2c35b86af028a07942bb8205036e02041fa838d07de06ac19481d509be09146138823104e1fec40a82c7102d06ae017801d004a00b440d8823104e20340d5880b123a35da102c1b701020cdc70a82b503aa0814194802f003a0094016881b1046209c40681ab103e2084310857f136d07961358145010204e41c78389005e007401281e50c763854041829d041e174c2a7860507b10a76040863b0d5e1adc1c7838d055e1a0430d8ca90ca22174426886110b2216c1238f2a83cb09ac040838f071200bc00e820b057a079431b829c858f0b6c1b242bd84d600bc00e820b071227345978c8516850abe1c78389053b174c2ab426b810204e419c8cac848f0d2c3ea87ef03561a82111c22301021adc411422395ce020409c81b71c32091470a881d1022020416d81b3102a202c74087fb0fae0ca4397880d06120abc0f0817106721a446ab4145836e204209cc13901020e3c1c68684827302041fa802d1a7a04e40db8081005e0074012802d03a6051440688110ff2206c185845f0446205209cc1390ff1091631c81e987120e3425c8466835709ac0d541b78d7602020a3cf9913bd02060a38081003a00941638087036e167c41141b7848a051c040801d004a0b1c04381b707120e2c1eb85fd048e0a740e48823058e0204017801d03d20a5600f8210848f0914040801d004a0b1c04381b705290916040801d004a0b1c0438821071e0e241c585910ae617f41eb41478102007401282c7010e06dc0a387fe83cf030451541c9968e2d2c2af8b3a836f0e241c585ff0c060f5a0a3c2df028e0724322836b0d8617c4040829b1012079c80582c700ea00bc016801d004a206c41280831d2a205c68087dd0e3e09140f08821010e0fd41c4838d1dda207c0db87b1102a12ec12341478c8a204415e857d0bfe051a15ec081003a00941638645010e0e3c1c4838b07ae17f42b9900b058e0b7c412861f00ea3ca43ea87dd0fde1c7c17182bd04890b8e1c48081003a0094163808707160f5c2fe8603053b07845e68c191836011c12f8fc0848f128c21d8c0f1792136c3ac41c98102007401282c7010e0e241c586c1086e16641eb857d0b22091c40888250c3e3ca43ee871f05be020400e8025058e020c03a829d103e208440181c905ce32043fc880b03c20ccc77a41c98632187c32487e10d9e1f5c3d686b3104e194c70b81430cfd051e41188250c3e02043ff82df0c921f543f7802f003a009401686b50d82209c40d8a0d0ff609ac1a8880d05e2200c0a3831d060e0c6c3fc81c905c6202a0a3c6530c3e0b7c32487d70f5a32ac3cc9075101620540a387f885e30074191832721210b1e1ec86051626204a14ac0810ffe16042c18597103d09ae26284c708e6205a123c0810ffd07fe0208d8283d318c400e8025010e020c2ce8c7e836f1ffc40581e9103d06ae26587fa83330d1433e4127850e28ea040c0811049049677f816a8103336c04084371025037e16282cb04a9036e23b80f309bd020606d8cdb0c06168406f81ab01b60a5470c86b50d7e0bac0408cdb07de17f430185a1071e0e2c2bb83f5004a00b409281ff036e06641c1835d088e0d6426f812703de1fea0dbc603211e200a0ccc0db052a38641bc85a119b6180c2fe808107de0e3c1c585770d7e1ad409281ff05d60fd41c4802f003a0094016824704d631f417881b7065a0c941098c9109763f1c0b481271efa06641638827102e18fc40a42c790ea034c43441b7903a06dc3fc426b86f20a3a0ffc6b50d7e0bac1fb83f504d60e0c1978323097e19c413c838f07120e3410181ff04ae190a135c37904f5049617583ef07ea007401280a918d6339c3db8383017a137c163835b06b209ac1288125040607fc0f784a70622212442584c717650a560408cdb0bfa180c2d08233071200741c58b0b161e2bec57a8b0d0f5e1d9c74f89c283570e3c1c58577104220443fa82eb0d7e1ad412a83011046209c11082e10c96194c1aa880881bf036c0408cdb0bfa16841c7838b0aee0dac70c838b16162c3c84c8afa81b7336c1f784390b4215ea040ccdb07de10e42d0838b0712036c04083dc81b706b466d83ef0bfa180c21585a1071e0e2c2bb83f5004a036c17586bf0d6a) (q (ReplayFast.packedGroup 6 0x28da145c1e7022e0a2c573840b940226bc6f389de85172b9c205828b0b422e7c6f38a6c8b43100c68b80ab1bd21ddc36b85a10c1f018c6b489768b43345c07889488817102c1454481a03e2f72205cae701560fde80f8bce863b407c4c3428b8156303a08bc1e7063a2754201838715ce2e14276840b022e157c1fb8fb31d921dd439084810516183c68b85a08c1f16fc2cec42b0c0d12063628bb304da3bf4628895687ef2b9c5c2840b022e157c201860f0d8a3bfc5df41178b7e13b41c3842b022e169c76480c10eea2dac2408e40822f10ac2ce85bf080610ac06083f7022e09b455f81591a8d167682e8bd888172e14306859d0816345c4cc85451cf6112c68b8d5d02521de44ca460f9a2e266a2cec59d15cd183621585c3815616c60608bce85f300ec2018edd04320be22afc05d0abd10ee0558c20863b079c4ea831d15ce10ec6a88c0d0876100c29086c508060e1c4d1897f1f663bf44ac454f8cf6170c2a7443b8876345c2d845f192b63bf44c045b188060e1c2ce899313361b147d985a192fa3bf44aa459d80ba2e142afccb11bad10ee21585bf018235445e4843b0a43359c6cc81248877100c1c389891f661b144a88efd12f50fde3628ba8863b0c741fb840b815630621fbcae707ee13b42ff8c0e87ef0fdc2158ebf0abe25ba1fbcae700ba32c421a431d8856417215ed01f12e1079e4ea817982f214840f382bd163a16bc2df84f30b390af615e81e715ce0c741fb806315ce102c60a8c250dd21bac38286d71ad22bb44cc440b80a22b9c2fa904118262ed4275814108150fde0318bcb179e13ac0be8c250dd61bb436b87111ad2260c024904111de2e9218ecae703ce0af42d0843b08560fdc5368c1906360c721fbc43b0b6217d4537899907a60fda21dcbcf0bea2f32190cd5112bd0af60f382bd012a0e3c7cd84f3012a0e3c2ce42bd812a0e3c7cd8b2e84473f344c341e795ce079c111806320ca2e1a111c22306a22c72111c095071e2e2a0f3c2231c2216fc1c881e684472b9c2d082230be210ec21582bd064110ee21d84eb182517c621585d30bbb17d453745d38bea03022d8c43b09d617d460a4223812a0e3c21582228b432d1c2fa8b488643030453f42bd808e02541c782bd0092410418d8a7b14923a4412d8371055a05043ba87050e8a1d5c6bf8321072a2864339844b1f5d0af64a3899f07723a442478775057a25622c1cb25071e2c82290c1790a42160c2d085af8b7e3e6a2d6cae71aa225ba2d0cae71aa216fc2cecfcd130516667e689628b07160c7b18b1c8b2f3d8c515458386a22d2a1a5c4031b1e1f341a587c90ee514862908b8a8697100c1a545218bfe2e2226fc049012a36ac21380651a5a0a3c6a982c3044e039404144d19aa22b9a233c2c307b10ffe04a81bf8912109c1bc417988ce27545c48ae707fe2e145c58179037e2c72262c5a506f5129e6b38fad18a106fe20183d31d723dc4225851d09da10cc12f877502863cd20bccb8b15ce2e141ff81bf15ce2c740bc8b6688a714ac25341bf83ce097c70881bf08a628dc276840308661df4389877b19de1dcc3628049098a050c0bb8429202202a2262c47f098a13b42158da10903142440c445396d6366451b41bf83ce38440df8117154506fe708825f09da100c219877d0e261dec67787750e0a1c843628387028606fc2418be307de3ed453084ab0b5216ac22784570c1a328a0dfcabb1426109c0bbc04900ca34b4689827f02e60a8c85081be822f0e1c20184ed08661dd423f87730eda1c14362813115be05dc2688116840b2ccc0608a2e83cf10ac0f38b2e82f3100c6f48773187e05e44da876100c6419404884ed070e129c02382051f123a2c290821d185e114c3c284810f52137c6f6457ba03e2cd22bbc3711e0a42840e2455f87a6012403288f70a120674675455784462dba299ca8f1f5a11a21ffcae70a660ffc4b7454f8cf634621ffc3ff163914ee3f48287202d14ce5a1899309e7378c62944df8b5e158225ccebb072e314c3e486d2835700ec0d5445f8252112c22f44a79bae011c7b4443b807210ea23dc9e91a6e276a233c467170a11ec5b384a39a6e2e2223dcae708ee2b9c1ff896e88ef100c6f487770dae03c44b2447396a20c8c516446795ce407c5c2445f8ce61ff221dc0fd1bf10ffe6eb8de118a509161228a5487ef012435543f58e4204c424183ef095619542d843ef812637421efc5ad0e7103c602e8d68803b007407843d9803a3ffa07ac01d01e9039600e80e4843f007410f43b9803a317a1dbc01d076d0ec600e8d70871f0074814438d803a346a1c5c01d0cc10e2600e8e0a87070074331437b803a2bfa0fdc01d03f50de600e83fe840300741004031803a00c21bbc48b091a14ec7c2437586ea09646ea43759f3a1dd43e643658f7e31ea1aeceaf1c0d0c8e204832286b31f342928fc486ab0a1c70743518806396a1a5c0471ed50d162d285f28653097c05a430b855a0c2a193c55b0be50c9620184310eea1dcc3908ccd095a12ac3e485ca864739ac3f4431d803a317c2fa848b091a14e46dd431b803a061c2148dad00ca012463780bf012a02ac81481a5058a03a42fa9026863300746378c5f023e359a189c27f0623109c696430f80fe1c64564430b8476381c702877500163fe2184c30915f5078e01c87750ee6) (ReplayFast.packedGroup 6 0x1d8461f8c5b1c3e26d4407827f0ab62e1c2f98b8c868b23c44b743278f9a1dd43828be302e60e1c478832707ea25aa0bbc0ab001d029e007860f01360eac0788aa70156029c5b38d171711029e0bb80a6859f057c84b4177880604dc2418cc7171610c43ba8721171215145ac8e7b0cf63442053c1e1018a024c201838712d62dbc02e80370f9a0d743ba8edd19f20fbc00982370a1a1b1c3d58560801f128c307800f014e0b3c5518a910f9a0d4c57384ed02860d145568a110f1e097c0bb8aae868b1f343b987610eea33340318c5b1cca203c8328aad155e09fc2ad8aa905ef097c1a28c30859f161c58e87cd0eea1c145f18a61069e0e1c20183ef0cbe04dc06280490ee61d843bd8cef0e3201fc390823b0c6e0bdc3a0873f0f061d341678ae709da3ed46bf844f08ae3a741d6855d0e910b3e03f8719009218dc0d68cc70b820aa41678ac88b0f1f343ba870517c605cc1c3832707eb10ac2ab8a3706ba31bc5b84327870e100c3e6877507de16943b9876118b6387c732880f16e209fc1938b6a814f18d430f88f112be1f343ba870517c629841a7838708060fbc32f8137018a01443bd86cb0e3201fc390823b0c6e029c57384ed1f6a112c22784571d3614742c3855d1441029e3e6877500fe1c6402880c5047604dc31b88f1198e25a2007c4a30c1e18ec5b383f5153201243e687750e3201fc11d800f043a01240538aa087eb2c743e68775026e0e1c20180c5009216fc3bd86cb0e3201fc390823b0c6e0fd402480a716b118ee47886350c762532007c043029e096c156800f0c6d18ee478895f0f9a1dd409b83870806031402885bf11e21dec365871900fe1c8411d86370c760fd657384ed1f6a112c22784571d36147478785870aba0fd231dc0a712d118de12d82ad159118d62be825311e2258c215857d07560f6c11d88b8814f057c0534631941e13cc49d44a3954e026c1d580f10c1e128c1a98b668c4f13cc4a044a381360eac078860f16ce128c58e8051198e31ac12c8137018a25bc5ac823918a60ab418786d4864b053c33d83e307d60c92312c5a910bd187e4a684f31521182e4a884f315290d4e6638f44843b0124723816b0151060e6d789b5101e3a2c1a9821d01c6060c305870a8c3b078c3e6442f818a00ec1b2842f02fe3aec068907086cb018c1b2460f970a100c84f460d87fe25ca2fac391087710ac21d894d00c60c8c4bc87cd0ee630fc3b08daf18f63a2c0b9897308d61e1a2f8c9751f92257a1a5c93f12be25341918979071e25cc1a5817f0d0d0bc62f882f112d600dc82b8b1685e3026c1d580f105e21974761894d1c6625a22f8c5f1149a250c6cd8c55145517c62f88b1712d641fc2fa8b708be3100c178895f08aa363a25cc4b92005177611d85dd1d822d6a2eeccef0ef61f322a7c4ed0a9d170612f825b176d0abe47c88b904820aba2ddc77b19de08ec7828b548b6710ac1d5825307b6168657385a11652258c1b8824112421b0449145a19ade08ec782897a8a87289c6f289408a6f37944b8431d9ace3144094825902ed06ae201809b075603c457381ab1bd237341c8831c83573e5c21580c10722251419181ab1339138e060893e897300ec7b684b8895f25246298a3288fb139c535445f818228f221dc93f018225aa1fbc42508bd0be62498378857b41fc51b41dd807633e476e823905f1045e5578d6512f103c60f3811701e2276c2fc811681e32e1457381dd01e20af40318e7d08062aac77e86c516b90af615e80631cfa13b420186c508661dcc61f87611b5e05cc0319065049a345c29b8e8b08d6407c5518b6b16aa109424a826d02b2138c09181210cd6032c2a18cde857b018c73e84ed08060af42a28a8f1d3604a422587fd0f1a19ec36c843a857b375c03187770dae35a415e896a81e32b9c5c281dd07ee100c0788d170d8a2d741368c5081e3100c6f487770dae11f4078897488fb100c6f487770dae1dd439084ed0a8a3a6c2258fb5095e10ee2058efd01e225a2205cd5112990fde5c28ae703ba102c2018de9203e1dd439084ed0b7e100c1c386c507ee04c424183ef0956170451b81778efa1c4c3bd8cef085205da1fbc42b15723bf41fb440b970a2b9c80f861c87ef2d540608a348357176c5b481ab12e10a2e01d8ede83bb100c573840b03ba0fdc1458c1887ef0774573840b0156407c5ed41dd95ce077420584030bea0fdc68b8de90eee1b5c30743f795ce102c2fa83f68817102c21d445f892616ec1bc428b8b6635742a58c4908be3cda0eec1dd0bba290a0eecae703ba13b4201860d051630641dc8d5d189211f40948481889610b2145c5f51a2e157c4cc41dd83ba29dc2fa8a7483bb0a2c0ee8d1708750776145842b08160774610440b8bea303a145c42b0bee03045ea411783ce2b9c08b828b08162b9c2d084810be2018c60684ed1cfa187c76487750e4233345558efd0a9e2d7230fc40315ae3bf43628bbe8be3100c1c38a8114ea3ecc2768de914321dd477e8721199a29242a7c54f1f9612ba240ca431722379c24045a188062b9c2d085451cf6112c30f80630c4a13b473e8de90eea1ddc39086d7095e379c68b8d690be1189668b8d5112e1187e2a28e7b0896100c5738a6909da37a43ba8721095e3bfc5ac45a18b42407c5b3461d9aa225aa2d0c5a1064630422d0ca69203e))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec1d88c5d166507661d5817915ce026c078818103b207a45c981e300c6381447887cd047626743bd901d19de3c145de41e983b2060400281dd17260ec45c741e383b2060404d83ab02f203c40028b4f03ba2d341d88c5b16a107760bc906d15cd07660c0817915ce018c00284031bd241941d58ae7013603c43bd81d919de07740318e0500a208ec7828ba1028a2d820eec3ab013603c43bd81d919de0144573823b1e0a14cc1d88145176507660318e05164e2c941d88b208303026c1d5817901e22b9c03184030f9a419470287751c1e07a4666827f0ab606040ec81dd06a22f5c17b8bd283bb3f4c59841d980c607a42ad8e0f04fe1f343ba8ccd1c0a419458e845316d60bdc5b8418181360eac0bc80f100c638140c08b9501360eac0bc80f100c61f343ba8ccd15ce41940028b1f04be30c42d2837b171d06063e68775199a1c840318e0515ce4194002854f151e05645dc8bb306f62c5473a85a5186105e60c08178830708fc312418189e62c720bcc005204a25ba053c40308621dd4666806306aa0c92049cc3f0ec2060a02ec7cd0eea1d5c5928f7516dd004e0468ae6800b029c04981811e262acc002801300ba100c2188ae71aa2024c0bc81d90afa1dec67785bf08561eec13f81dd142e388430341dd80ba100c218877b19de004c57382631b8a029c0028775199a354404981790ee61d8404a806318b641944078acd0b0217142d28e01155d07662058ae68303029c02e85af000905e61d5809b03ce255468b8ace812701740098ae7000a100c2188773187e1dec67787750e0a33340538d7f1b2e05e42d78f1316b22b9c6a881810f7609fc51e8e2101250606789857d08560eac6dd851d12d2098c2e285a50c1a24fa0bcc3ab15ce026c0f38f130b5a345c5da87bb04fe29b41888c12823305946b34005814e0014789811915420014215817920ba2a8a0bccaa300ba100c218877b19de004c57387bb1b8a085c3ba8757008a396422c8451142e100c21887750eae0e5c13187730ec23334191880f09b619dc3d24119880610c43b98c3f00262b9c6cb8005085628f482e8b66800b004c5738d5100260eac04d81790806017457380a71fa62a8c2018fd308621dec67787750e321c1466685bf093a0314095859904be149411d8c3106b23c1400282a907d616ac315836f0fce04620bbc57d02220f6c12982ae80bb004c268805d030205dc02e8ad100260eac04d817900a22b9c053904103b2077450b80651ace0c6c26f8129159a13ac0f18aa083bb004c57380a7012a018c62d9065159a0e3c56941d98afa10ac6dd894b129e147411d81eb0e363c120bbc17700ba06060558aac82ef0174009809b08060eac0bc81dd02ee2af432b8a9c82ef012400983ab013605e457380a7012a100c820818103b201946b3831b0252086c0f184eb09be05da0f1c4350ef61df4677871303c5086e55886571525078e2bb8a9083b3284c32b8a0e8303100c0318c5b20ca05dc1c78abf0cae2a7a0bbcabb0cae2a6a02ec05d00f702ac5c5405d80ba004c57380a708f23e6c00980a7147a0eac573809b02f21c1c03d831b0127137c5c3407b875610ac2be8dbb0a8e25cc2a883fe80bb029c009805d00f610ac2e180a70026017403d80ab14dd01ee1d5809b02f210ac03d80930182088a049c3ab013605e42be8ae7080607640248c510636410412c8093162e2d545b880430615024e62882590862195c3bd8b1519de0dc416382a506262c8203dca251f9228da02ec01308f22b9a009c0a7011a100c04984310eee1b5c0538733002605dc02e81e3009e343c01b807b1546284402e818083c7017420184310eee1b5c2df842b0c16030401d863100f606061aa81808027024c0bb84f3002505de04985bf014e1ccc21d409381260234053409381262b4404980a702c21ccc2018d5d02ee07747cb8241006e30042fb8abe83bb254432b894a82ef05dc05381611aba024c0ee8a9118a61b5c3bb842b15462aac70385d3155d07760bb80a702c23574049803703ba415c50741dd812201741c38aa315220c8c0f184b882ef029c04987331299024e053808d0126029c399817703ba3e5c5b741dd8bea261a0bbc42b014e1ccc049857d07560f6c0b08d5d04a605dc04980a702c210ac399857d07560f6c2be8d5d04a63b0c45388b9026a25820ecc5f112d505de12088b88127029c04680a702c2024c07ccd5d1715024e21580f90b6203e404980a70e662dbc02285f5164a08e40bb810b148905de02e838703c612e452240f9814e03e468780330e662c7482b896e81f3029c39980f9144a13cc49f40f981f2029c399809502ee0c8c593417782ee2dc415e896a81f3029c39980950bb603e449f81dd146d03e61c780f912be2c5c217858281f3010c201817716d603e44b5417780c6024c1c3861d069503e611c8e78802700dc02e80c50126100c1c38012814f003c5c240138f9a23a43ba87730eee33e400987610dae389403c80f90a1e086c049838703b21b1c3c287ab0ac2169c3c08411090e11b2007caa702ee029c3e687750e0a1c84478800f0c1e100c1c383ef17c629841a78327068a2b9c27687e51f6a35fc227845706ba28f42908b8686bb3334390865f12ee16a42a78a20868b0e1c1a283ad17160d7451e8cbf17190eb61c384030f9a1dd41f785a50ee6) (q (ReplayFast.packedGroup 6 0x10c21acc0371ac50d4607e8e98869f33d4273891a86970f8445c43458ef633bc7db82a283db034c0f64327880a3b4c4ea43258bd60f02190c03f064234ea191c6e701790c8636f8c8718062e220f5c1eb14cd0c762768a688637097466a431984520f02187c7e3061d0c4e12d8b5685ef0bdc5b943118aa60b42187c3c717f229940398c4a861710142048a5a860311fc71542bb88fe053c2164251857619042a38e8c801f055c007421f843e09420f5c71d03d50be6187872482db114422c816c85ef00145bc42f184a622c2176cf7f05d9019e16582c300ce03341c142ed8c2a126c3098554859f112406642c798da25b215eca2b04b6291a157c03b0ebe0e5a0a2c09312ed00160028145080600f404941e984ca399a0a2c1451715060e2508182828b0abc0f48005007a0514624854b0806374c12c8df31a0907a615781e916cd0abe1578005029a2e12157c005007a027436e87751c0e0aa65c582478bee2e32122c03d1ba5088e032821ba09231f210bc26116c107a6002868f06e9079e13785d883c71f0402983a9055637c20eec45b189100ae00c802a83b316dc17c41ab831238c20ccc50502b9045608a8dae830711341ef4181891a0de20bcc0c506c905de70387750dba389a0a2c005163a0974201900c824319ec80a82d481e3190423140b184ba4032002c00513a9024e1328dd2801f123c588400784c62d52002c007000a061c003800502b640ec0078093000e00140ad848f01360eac05880f103ce15f434784bf0982139422584350ef61ddc67786d7024216cc0a2803305da260a090c4031cad03c632e8a3c8163003c002809b08560eac058865d02ee079a058c09314de060451540a78b4a33c2049c007000a056c2478e6302e6048400c8da680bb400469e400f800e41140024007970a001c049885115cd001e00780071d7e0172007c00700ba024c573800f10a2100c3628efd16a9024e0499025001d024e0538093000e017405581ab16dd029e049800700ba100c00781531aba427c5b74093800e026c1d58093014e03c2049c0070126029e2018fd311e225aa049c007001e1974049840308621dd43ab8c5d146d024e32e840300c6383c049909f1ce5024e0318e0f022606b42ed80630122100c1c38283050210c43ba87730eee1d5c61f87610dae3174058880f1d1625ac0718037012639440c1907a800f001c03d805c800f026c1d5805d014e05e407887cd0eea1c845738ccd0a9e1dcc3b0800f1dfa100c1c3819903b2169c5118007146a41ec6cc8bb283b31f343ba872102f22b9c666854f1dfa13b40ec831d16c107660bc8ae70f9a1dd43908ccd0a9e3bf4523419980ba3bf404d83ab01e21f343b98761187e2b9c2018c2500c602c47f38eef176605cc2358b61092a10941804179a04a0012053c0a70f9a1dd43908ae7199a153c02e800f1dfa157c4b440a780ba0b3c053800f0cba054c7ad825911e224fc3e687730ec21dd46668eef12d2053c33d80bb0b8e25e4262897281f3097c12340bb88fe139c6b08ed0814f001404d83ab01e2197451e80a700ba001404d83ab01e2054c07c40a7800a026c1d580f102a63d6c12c805d059e029c5ac405d80ba02ec51f81d918a209640028d6702b21974573819902f202ec2ee41d9817605e429b819980ba001404d83ab01e2197405d8a3e82f32d0c05dc0bb00ba00142018179033207648128ae71bd207743ba87571eea01245e781450b7507660cc857d000a100c21583ab07b6094c0ec865d15ce13b46f487750ef61ddc3ab8cef0dae3dd42d08159028608ec48941d98332100c32b8542833300142018199204a2b9c6f487750eae317458b4199800a066432e8ae70abe407c4b14199944e3e5c49e4179800a026c1d580f1204a05e4002809b075603c432e80bb00ba06040cc82f114a2251c62e87c318a506665298d9b095d0606708862682f3001404d83ab01e2197405d805d0806427c51340bb83b205e40c0805100ba001420181e3204a2b9c6f487750ef61df43908cef0e26129c0a281e91b3231446b38259025201942768113085608ec2bb82a905462ecc13f87790df6142405d86290332047447541e9800a01440a28403204a2b9c6f4877b19de08ec7828a4683c707640bc8181000a100c0f18ae71bd21dec3bb8cef0dae35bc4bb8051028a08ec782896883c707640c0805d000a19746f2893e83b3100c002805d030207645738de90eea1c8427680510856078c0f48a251b3231446b38129042e15f41d585090baa0ea4225904f180e15cc47f8b52842f15f42ce41e9945631446b383191f59078e00281d908ee2b9a0ecc65d204a23c449e4179830200140bc8ae703b2077629284ed0f9a1dec3658cef0eea333412f823b02860d6461882a90b123cd433c86750b520dcc22786d10c9507662df8005094e00140bc832115cd0606002809b075603c40bcc153151d017604d83ab02f22b9c078818103b201740ee80af08e63f2462d8bd683bb026c1d5817901e206040ec8ae700ba077403180051f922f541d8906517a507761d5817915ce026c078818103b201740028b4f03ba0ec45a6405d880637a43b98c3f0eea1d5c0318e05015e01740f18f750489078e80f8b3680bb100c6f487750eae018c832800503c63dd402e83b116d5078e2018de90eea1d5c0319065000a) (ReplayFast.packedGroup 6 0x2dea11ac25b04760ab417c82a2840f04a4547872a8243054412483a7024106462cc858881030b5474986dd0eea3b445cc405f96ce0c040d88041032203045bc800500be15ac69885f70e760c04399816d0102374a0c8c05f16f2081c0c884af09590646103819116f2017c180860702da08d41308a34846b01043e78b3f1ba6101460b4217880a16b2103cb7900be081c257854e840f06445bc805f0602181c347816d1fae096410b8cf31c0d05b6347816c8323081c5bc800503221f8c51c41918bee081c0c88556840f0c045bc8207081201047118e6c840f1ccc2fb85f31fad064679e8a6c82db09bc1bb8d3e81ab13445c0405f86021ccc02f89d100be0bdc06a8e1b032209fc58b8cff16d9035602f8a3700be0bdc0b6820701aa17fc5b88b1720a22db206ac2f700be0c04399816d040e181c5e78d5f01a9081e2fb87e3179e2c5c1348b6c82db2d9402fc2f7060205b402f81b18e6627520b6c0691a62030470d84230fb617dc48088f30a0a1a3c1e08475088a10fc25d405f836217fc0d8816d16f2010417b83010e6632a413c809f040e017c5128b270b322c92103c505079a058c1f88e6d06fe1a4c6a48ee5087e39dc1a1858f0ace190465286c2836305b45bc83010c0e14143478f67064228945938a91050e1f3c7f0817f164105b65bc82f706021ccc2fb87e302da28945a384c5164905b60208ca9013e1b7c6438505180609f45ce40d5879a1ccc4e5809f0dc61e4406a841f1dca156c2488bd081ab1b6c61f86e30f22338c2048bd1084a29e427c8da9099a11ca02fc041013e1b8c671850500be161c537405f8082027c36f86f70db630ec61f86e319de338c03a8cd502da38241438f4b1b5231645db820705ae08d4004805f06da0afc36682ad029606c406a416d893a06b460e8bb90a563e9c1cc85a90b5604a40ab8ad30b6205b43ca84ee84fb2c8c132827d02c60e62180cb670c1a12a40248b79018217dc7238d6702520fa41ba865d1a620c02254c5f10bee189451b85f10bee1894534860d0be217dc81284a90c4b0a445b38257170a115446d8623850e2e322f8ca3d16ce183417b80490c4612bc2f8462396f2102431180451ed630342918c0e8c472de430fc409213d187622a88da8c2b128459d4613800a2f0a307c4091da211fc21287728c1b2d9c5c2860b990a27522fac28713bd09f613e811113c902ee05d8a028be71c3435489dc87d30fa470d45f19ace23b463545998dc6166436d45e18db630fc371879119de13cc5fe45df807a34ec04e814d168117767568a66895b001452c44a9942e38cc254837f148d0b4e0028d3114b1036624180c517c6298425680d701b2328c16987410dfa06c22ecc2651e7d174e0c68fce85ab098c0a882d507ce399a1b9c3bb1dd20dca2e8cb050751170e1bf84ff0b7706342dbc15503a5086636d8c3f0dc61e44677821917cd0fa603482910fb638f40e3822101050aee27382ba86eb00145f4430186022ecc2738aa107d22d52180cb6706ea139c18045b3800a27d22a3c00516ed0bee0268d37078e3cbc7aa80690a8e118c21f82fb07e60eea01fc03f0fe5064603283cd032116c65388d1d15a516b62048ff6826b031409a8f4685730cfc1a0826f057116866df80a08b3b07f474d449f893e1de412c906e87e30fc469f42e39eaa0f1c0268ad505c60fcc2888d0287330e64738459999de1e4461f821880bb056c2478dfd097e1a2c02e458984ca373a039c04b1f8e01ca15ac4eb0569161e6c58a708b073844514457b8fc629c22bbc27918560d02126c24d1e7500b62d3802c856b0ad476445738256392a235c46b0fd115ae44e87da8ac30f4c4d2844b000a2fcc81089f28abf01bc2118e3d11e63f54543455d89ce303a2aac3710385153e0028b728903120474d4545800a139c5f4454384be3c0a292c23b0a4a415229bc00513d914ce8448b188a43101401e90828a3336240fa42fb80d2110c21f89110061062e0268f71209e0b8a091c18b05f6048a187cf2f1eaa11a453283df04060c3a287c6731ecd143607e8c3489e7297c10c8bfe89b7139465c44d184ca274a262c4091c25130682f89c68973013403483c717f23a942b244af879a310a1f1c3e31765129e1e285690842413458144a3920235f2250c25f0a5602d2248c2871c85121e02483cd0fa111e621183c500de0ef42b38fbd00a215aa23bc25f093d11ce371879119de1b6c527907917b10d5e0028bea843309942d38287082a1b946388c5909f21fa46d482d70bc20864766805f06ae1c52236c01f192e0842235c6f107b50e861d08ef3084640f222ccf5507be3cba229c5f71835114601d8f6a889f17dc5b8444d800a2d8a0b6c047055a03140b680d8840f098410344498bee29c2103c2071ce10c6e01f831a88773554647412382aa048a21ac00516ad0d768338031194e19c217ec35d05fa02641bc440d881a177a201c48909210c2e201830a885f014c64d442581224202205c6210e610fd604b862287d70fe42e843a1878a0e821efc39b1e710f6e04887708763146456d40f196462bda015c0f100550eb679089ef026e26e2040c08116ad01ce0348073180a02221c7cf9315e90dee06f847486eb2aa45c78e3316d50dce0778030862f2394473830d062e238a1b7c4051da507ae29381ea86bb19bc17f4345868a))) (q (ReplayFast.packedGroup 6 0x7b40208407011e05120f6c03b2056381c3ba86dd080e360421580c1135e3ac475e408f92de153c1238219011e00ec203902b08a2360428e844b048a07b413989a683db09f4055824520560af470387770dae1dd438c803b080e36048158a250472416c03e800b03d909f6122902b04f9091601d84071b02112c228851d0432023c122827313a9091610c82450156381c14282591d061ddc36b8b1d0472096c03e80fd15c90a162038b1d04720d1213ec08f134d09a601d84072056360422a8a3e849321445714219848e08645c24245811e27520c1c5f717e1023e123808f0076381c59f877504b209847ce869716b103462048e5d05161dcc14b8ff0811f091c01d84071c0e2cfc2288d810eea1ddc12e86dd0dae287404780d10e05023e0478b850c5a0e140c1424398e6306a11ecdd918cd088e480832281e701bc21187db064603cc18c801c843b165c53742198076101c17342078c3e2e120f4c9db1ef227220eec42300de1f040298097189207746f9838d1a1a3e540f1ce85058a0b2407684a2838b01448118fbd1f3505be04b83a1084605ba0d5c0fd15e906662028a6a832f26fc165828482ef01bc04b845b019a11d4018839d1d2d05be2448d0d1be616d4244842300de025c70d87db0bde0f0423784d3071a1a5425d416d9ea212fa0aac35f0141054e03784230fb6386c71e8447032e046c233415180a226c423a8031087e16720a7c8f30781040e480842300de025c14782c3045a040a091d07d1aa50486211806f012e386c3ed8447031e38f447982c302070f044d883d881ab13fc2e940678cda019a064ca1d13a902fe3b9877d14c61c4c54584ed188d028617f866d05f901ce0398a6c810305dc4ea407381fa02040394087878a242c29a8f71012a2c0c25383f705a102067038de1047901ce0a1807280ff054c0c68e391f8501ce07e84ed1c0e1dd43bb877d00fe1b5c3898d9d1ad201f477d81c508ae002402d805904860d24396884e80cf19bc1bc405fa05e0a1c3de834d0f7500a66cc821c804f017c013806707a600a44d985410a6a1d1c69f402980e6019c014805f004e331c29b805f004e0324039c0670052153c0398d3100ce017c69b8027198e2dec06a85f90bc22a0a039c0670052017c0138cc716f214dc5bc800500ce00a45ba8b7900e6017c03380291a6e009c66381230ac101ce05f805f00ce34dc0138cc7014200a40408087000a01ca05fc0670052020439d81210143019c014808100be021c69b8027198e02844fe89eb13f227ec4d689ff070e11fc23540a180be019c050808787a6013403280868143017c0338d37010200a40508a5f0bbe1b6c83b86db187e1b8c3c88cef09e63022050cbe51672295c10c8d3a810317e4033407393e227bc4d589f30c1e27d2033c06700be009c66389d480cf009c039860700be2de4026800501020fc4736816d033234fc081845b07f62fc405f8a5900ca31f4223806704450206039860700be0bec5bc8005004e020469885c3095a102405040bf97da414459d408196f20014039860700be009c39d81210102028621887750dba23f4552407380be009c050807306fe058c3498e6d1a7e3aac1fc848d197e116c2828f67017d01ce5bc80a100be0bdc0398b8506de2e1a091c5450a41028602f8027198e17dc05082e3024502861bf80a082472de400285f70ed2017c0138cc7009a048c0328429035609e463e8d15075a228c13f81c71a523b62091cb79000a17dc013805f198e048c3948bef05a60eb420481e882470c2c090cb870a8a001429941039b8e34fa050c1630d2614147b380a08193331c4fb40bf8f8e1a340f181d3210a33642ca40a18aee09e436182e9068502060aa837f0d22152c1378cb51f0a0d0c09180c91dad009e5bc805f004e38d421a8b790102017c05080271c6a34c439d87331c6a001408189ec8143017c013808100ca025c026842918fa34542f3818f1a1a3a140188cbf085234540c780bf051a14140ef8e8d180a0e041fa81d68103009c032805f009a02041e98087810e166c75c408180be009c71a8d310102181c39d80a1151e314409485d516f20dd41ab84e708fe1202050c05f004e38d469880810c0e1cec5bc8435020616cc05081030242312422582bb13b104860818a030206053c768877b0d9611fc273804d072210b422583a90a3a11ec4f68f0f04762732081c2610489028600289ee8103009c2fb805f010209ec0d585f3121e05bc4514081997e3d12014c05f1a6e1f8c081402780be0bdc013815105ee009c01480a100be0c3c2fb8a47024201cc4d7808114d100a602f82f70052054617d810380be181c1248f1f020602ec2c58f5481770f1c03483bf1b723cba014c0a100be0bdc2fb8b59061e04842f9807300522814500867b14ca054448780ba82a30f1c0348565136202640fd8f54805310241e3804d005230545dd855d10dd00a60148b8482431f8c17140a185ee009c103402982a2098405086e30dc2338c6318120804f017c1e389b31e5e0f7c02f8f2f08b611746e38069009a1f8c2108d030a0a17942b685e91a9e186c01380290d0619c41ae83030d85081e02f82f705f6081a124c59b1ea9081e5d7805f05ee0c3c5fe820713ed01ce1e380690aca10842388403032a01ca103c263040e0f1c02680a10dc61b846718c630242) (q (ReplayFast.packedGroup 6 0x17dc7de8c931892152c02982911166043c0818a3f08fa22f435e88c10766007a039c01b0bee01c410b82910bfe31b412988b301a231b408180b1144901c6047801b0bee0a4410e83ab00e20284029854b18923ef406a80bf01be138464b80c301ba040c51f80a7060e29c40398a1e81bb237447088df028e224431082e10a1614b2061cfbd189217dc8278c28817f3ef42fb82911166048c08740a1814231b42fb829104a622cc081810901862232050c41f0bee0f148118ef3002a413c1de80bf0141030e07e8a1e8143164c45c4071883e023c00d821d0bee0eac06181e100a6152c6248c931f7a035427f8121024641f4050826f0d220dfc82785530b7630a41828e4505ca07e410380708143325c83e85f70522028406e81470206029e5ac89af04c2029a0a3c8dd11c215fc46f40dda0fa037c2fb82910ab208941da8c29185a323c834838108c2075c1098bfb04b2175c7ca80dd062e20142fa89a882473ef4624854b00a6107c00fd04f0192230400f86331af60f02090c08f0522043c46e88b30a62037c64b879f11c21f5c3108da50c9a235c7678890821f290c081c40900ae320c2fa40d583c20a44119824101aa2374298879d0f3e1e8c3eb8ecd1e56237c4708559052903561208297148603742fa40c3803617dc14885ff18da094c45980c306fe22dc14c80dd01a303444d740c3852222cc13a88b1028e0a1c51e40bf84722c72049c06f0846025c6228e1b08d20b140a88324810332a413c8c6d05e1006e5c5806f084608742fb8081017e014482c80932086152c62482711b82413c06483c1087e0dec00d40938bee035402890591f7201bc21180970126043c1e089b1020637cc22d8d0d08ea111448080c28207014403780970062108c74d82431986040c0ef410f81aa01440378423012e08a4018810f1d3637cc0f18d0c821f014482c8fb90846025c6618c7918ee040e0ad819681272e1482c825318da10ac2fb849d01aa14241a780930212048c48340938bee416406a8c6d1c0e1ddc36b809300f903560288120817f020410e85f7012e02fc029855e8193156461485750422083c161864104de0ada05fc081043a02fc0b7825318da17dc03784230192035405e8e1b088e245c71e890102060694161810f073a3d34159888d1176034c45a40c98bee01bc2118097019205dc60f89c51fb2282a064c06f0846025c064817783ba37cc22d8d0d096212cc25a816d04ea0dfc0bb83c1184e11140e84177812e108c6f98d0d091e11743a3822903b215bc0bb89bf058a33a20eec06f0846025c0ee83c118fa17dc480847509161414139c5cf0975090e1d48db30061077670d81d98bee17bc3cd8c79045a1844682828f1f7e09d4160835b0d2e058c15c40c9938a03220b7c081064e2e1a06ac42b0a120d3c45e40bf843a0f142fb8916810302040558081043a02fc5c283ff09ee0faa05fc21d010202fc82c8c6d0bee3a8406a87770dae01f4091c0fd15dd03566728b0e817f08740408e1b20b231b413f8469080e096468440818846025c10e81d90bee01bc70d827f017e014c0ee854b18923ef4091904f0f360f04237801b04b2020460880c9880e3f644eb40818102090c50340bf843a02fc70d827f0bee281c63a8b4a817f05bc70d827f017e275c63a8b1e817f101c2fb806f0846025c24e80c9017a23cc7c581730782381c26a8d0d0b4a26f405f40c99c0e1dec67787750dba386c13f8423012e07642fb827313c2032413e825905160a146c38fbf1aaa0352145c3c5205a0cec67e428584fe31b4153836b0d220d0213ec77b19de1dd436e8d0b054608e44e440c982520322139c77b19de1dd436e8e93139208e412d82a284d3023c5e842379e0628da10ec08f16cd081e237842e83cb3c440774145806e042a06ec0351e7e029a068c05706aa281a053c035167e29c2047c96f043a023c0f2809381fa2b9a047c21d011e0514049820701a2153c20484310ee630fc1458775199a08e47b68ebb08962e345c58b1d009e029c5c38e89154d029e05385e281a308744ea8409007603446e94093843a3db475d844b007610240a280dd012610c43b98c3f139e05cc10384bd0ea6281a103c20704390376047800517de00ec10e8d63011e306404781450076087460e8f6d1d760e5c3168d6300ae10242b4828b03ca10c411c82370ee614bc61f88fb1cde273c2cf828301ba102c481424589da13ac539421d811e10ac22f41ed880e0d540008d80828b25bc0a28407011e10ac01d8e070eea03046c08ccd089607b4134821d02b63ebc056867304b229e210ec1450856023c06081ed04d2169c01d84071b02112c7038775199a1dcc8158385043a013c63582590b8e19cc50884111482122427b84ba843b10ac04780c1205608720f6c42b018240ac5374145828a023c21580c103da24e449a8219850e3b140488005080e0e1470383551f623fa43bd800100c21e447b58d8109f214a428f8ecb087a2a220f6c08f085603040a2804103da3ac42cc894283db023c4bb8145828a023c215902b1c0e1dd406086dd1fda26ba0a2c08f028a07b449b849d035a101c0208219048a09942d38eb1210633dc37186db0f2230fc27c839f1b51091604789768433023c21584e283db40ac21580c1135e40ac01d842b0182101c0498a44828b023c0f68937011e) (ReplayFast.packedGroup 6 0x34206ec00501b9035605d8045010e05f47488773187e397c00280af01a903760098b270fc62c6206ac05b002639cc3f18b6281a314ac0f981f11b620a6c06981c28193123c06a40bb800e011400980bb01a21f8c06440d1800e0d5a064cc1709422d12022c087000e023c0228b891d221dd43ab8e68808b2e5c291842b018201147b78a4080ef10ac009802700b62b9c0028bc51d221dd438280c900ee029c5d1826d1a8e35fc0ac8ab6819310ac009802715ce3a443be871309d6001402d8f1317462a140c38ab681871c6429240bb80b62f2a053c4ed014d02d62958476800f023c0438851000d021e21580870025001e0038b8480ef016c3094007802610ac00389d5011e030405a8e7f1e26096403b80c30fc602ec53640c3800a160a03bc0950712004c73f82590b4a102411e80770a9d02d6215808f018202d451e40bb812a0e242d28045198902d604780950712169400984090a9e1f8c09c823d1711024e02d8a4c811f016c5b340078126023c5c6842b000e030410c8a3c800f016c00984df149a02d405d841f00b60a1c00380c90185001e7898006816b02d408c80128193101c02d80130192156c77283cd196e34242c08b6c816b10ac05a80c101a2107c06e8a3d050e3b147b185a7002601245a383cd1dca156c0648d9104b2098c7888a9281bb287c2508adc81ab056c25f40d1800a03447b18a2881a3001430a40b580b6004c05a80bb083e121c1e68ee50ab603e40618a4d0193101c14384910f8a1e441a686f10ef60a946d481b30865030e02d8af4816b004c26f805b01f202d45268287080e016c7038cb71a123fa43bd858119de1eec5d340b580b60ec405a8a1a811f281c215808f018208644d340bf83d2023a05dc05b0899024e0d88012811f27a402dc54f00b610ac00980270971021e0138ae680fb10ac009802715d501de3f18b8880e73cbc7aa8f1f0a7a013202cc0651daa109c0cf8c7d1aa63ddc147404d878e013403980590e1e03ac16185750175016603483bf077631dc1f9805880e73ba46e1891080b700145b984590025016616180e4803703bc543401392de006c047800500e6004c03b805913ce2f1c13282411fb23c346398ccb080202fc52540598036024c1328035138e1b7c36e86d70eea021c12082a11e1a31cc6a08e0700fa0b641a3805900b60a22043c08f0036024c064807700e6294401a85d880ef001403b80d1010e030c7868a38818701dc06140d180ee006c0618241010e09947ec8c731996100405fc27f00aa31f2043c077002614da03bc087019201dc00d809304ca3f647868198810f004c06480770482006c2df808700a602fc06884890f82024c1328035138e3f6478684c10dc61b7c1f38d0709ca338c36b85d10ce601f422d8fa501fa287c0b1827b1002353a068c0c900ee090400d809304ca271c1508fd91e1a130436f836b07ca139436b807d01ee03440ea81d702e6063409480fb142d034618e8a1e819301dc00d809304ca3ad2049c01313a9021e0098073003616fc04040138a9e01dc1ac8a3d00260324049804f1a1e0342009c0d500ee0904009877b19de021a009c08f002602fc064807308563a445b58095071217947c1409380e6024a06ac07301923c4c049c253002601dc120801b0856024a064c01300ee023c120801b01aa001c0648ea11c3609fc1518d090e4a0f9c2028ccd07c62f4a06ac01300ee0904039842b01923304129834a81930324068c013011e2bd2064c07704820d44009808f19ca2da2049c5bf02220f840788924802703240098092819301dc12080d12036024e00d85bf0192024c1a940c981922b9a068c0870e4e1b5c7cf40c980ee2e1412080fd0191029e13180a681933a646724093817e3a8404940c380e6151a05fc42b003616fc0398606814331b45a3854314d9021e00d8dc516b101de5c4807380e6275410e854f1b7a01dc2d7801a80ef0f147b88077094e01dc04383c51b7a0284485851d00362e3405f8a6906522d0a05fcf710896242c28e801b09ce127a050c01b17362c8412f82391e062902043c21d00ee11e42a7407780ee01cc4ea4077843a153c0e2854f00ee36f410e40778a9e01dc043821c80ef01dc05f808f003609a4050825f047208da05fc54f003616fc02883c5074a150429a83a3012a107c058c55308c616f42208378814f1b140a482f480ef01dc10e40a1811e2cba03bc54f00de107c02883c5074a162c1de40738a9e01dc00d821d01423ef44e386df0dae1b6c61f86e319de09942fc803514e22d2c2048cd5139e08e478481b306d601cc58740a18036271c36d8c3f151a28f203bc21d0ed6006c5c68cd1138d01ce01c840900ae273c03b8cd48037006c2a740718bde0de200dc01b12dd007e120814480372e2c00d85f7003e02ac039401f803e006c2fb8291043a02847de80b100e2090408180a680e3015c20480711c1902c600d8a3c814f3ef46498c490a96201445980df192e37cc0a38d0507660ed46868e850401028600d85f7052208740508c6d04a6029c45940a18bee0a441e28a3d0c46236200fc01f015617dc00d8073971a28f483f8b1c80e3290c1438b9e803f08740398fbd011e006c03883ab0bee014c2a580d5003e0284053c1031479028610e8fbd1892325c2a58053011e006c2fb8291209e032421d80dc803f)))) (q (q (ReplayFast.packedGroup 6 0x3cc20a80bf01a20a1c11d825b1e2a02cc392800b0e32313a002c1ad0bb6014402280a12082001404980f5168e265c5da828704722a341b8825b053d03d682080a7050e03d43bf9013062503d64be898b06e2096c72640a798b62cea002c2530bb6001414880f51165028602281ad0bb6048c04980a7183202844cb40a7824e029c11d899917de00e460041278bb625945a481c905b5048e2ed8606808b3e6c02280511f364104091841501e60324143823b04b602cc0a080090469048e0918045017d048e5a382e3017e359c0c3903302ca048c0878b4882472a5c5958135167903766b280dc8243105c1e1868d00a60a74754853d087e11d416585751c9d04662809006821f0a1c3f48d8d209500062d38cc518ce000481f87b2814f08ec12f80a700021cd2053c23b050e097c053410389ea3e9207dd047185102d620b8f491dce0f2c7748eb3076d001e5c2800715cd01067a9858b1dcd001e020800713aa02d4300808d02c240ec07d8a2b14de169c3ac8a4c81f73a0c12c8161015200cc2818415050e03ec02b8a8d0dd61b5c03c80f7039e075c0b9836b1e2d03ee0b08e8304b2023481d89651306266420a80910b4e0e1463085c90eaa19cc2bc8716816b021c05a8161207641fc05f40f9882e0f246a1400f9ece37fc34a84650886003a002c005058d03d6002812681e700145d740ef800a13c2075c00517f903760028ac481ab00144c740d1800a2d92064c00516fd030e0028be0817f001458d4087800a297a003c605000d01060208b070082021c6068a69003e264a043c041181a016405f85db010e01045f4804118b628fa05fca01008301045734093882e02548398051053a0f0c754863d1dd2116c07a847509ea024c2a885131e261f1c6cf86a30d06056c78381a10c12193c36140bb87a240cc0d188ae809b3b9c7978f550b1a14440268f1e808301644ea816120761ccc74182590f1600cc0468041168e02ec7e08603134241fc53f40bb94a241fc4c2404182c240ec39982531d0609643c58033011a02ec7e08041082e350c301803304b23f041048e55117e28c4293810b12cd01060b0903b011a1ccc02083dd1caa22e205dc7331d060964046896b0efe2932039c069009202547aa83c700e614f410181fb185207941df40b5800a25b2053c7350546002c06187248127107c2448378811f40dc16f4087812a105c0248069079640941b9407d82be02b203bd073053a0144754904f0621016e20b80511e3a2a3a02cc00516f101161e88d32808302343998e8302c2140c1ee908b201d00a60028afc80270f440c54007800a27dc3998afc800b001c2ff802900ee010400280290026011402c8d2b0125004e0148007085617dc022804100b6021c03e8012810f021c00385f7030a3e1a009c42b0026009c00385f704922d4202dc0290856001c2fb8041008a001402d807da0ba281a02dc0070bee281c2158013004e025c00385f70092061c26f80f2800b00a40024041805201042248006808b01f4014c029195e021a014c08f085600a405d8044805302d4043842b0026009c00385f700b6029c04b80bf009200a46b385091f1e23dc1eb815301e502d604780b5008a10ac05dd05d13a902d62158013004e001c2fb805b014e025c03280bf0092137c0c380f307ae31341658cea814f023c0208a431ef2289202cc0970026012c2158027000e17dc02c855e808b28f4020c0070bee2e3404381ad014e023c02080450812381c7b28dfb1b02374c3ba877b0ee6147422582590dba33bc61f8d75025202d40968287056a36a40b981af054e08cc66f8fc3171d02d636e8d750252001c75b8d04814f023c0538087187a2e12053c045000e02ac0478087000e0ad40f6844b1bbe276203bc453000d011602280a6800b00140c18006808b021c0228b1d063634ec12e86e30db633bc61f8076808b021c02282b5170d011658e808f010e06b4009804513aa01242a78069083e0f346a4847119d5029e12380068127001c2fb8b4a80fb016c2278006808b3de45c440079716004c2158007008a023c060807d01261f8c2578a711c1228aa049c08f08560014060804514b101f6003808f1e7a10ac0608a6d008b001c2048045011e384c009854f095e2e2203bc2871b5206cc15240458026153c003808f1fd61f8c58e8e091719001e009804513aa01f400384871479001e4ea809300fa001c2158077018212b203ec013008a024c00389d5016a01f42a787e3171901f603e82b5171e029c3f28bb31dfa2aa203ec0130856009c03e860f160d02d604980070026275402480451e2602d404380bb09d605f4748877d0e2603243f1824d16c203dc2aa40c989d605f400288ef16ad02ee002801316ea1f8c5cd40b593aa024c7898409000e0a1c04382b51766098c1b887bb1e2e1c946778175199a1dec53c84330ce613940648aa8812710ac009802713aa011405d8ae70126030405a8e910eea3334068857b008a275405d8093002610ac0138ae7000a030405a8e910eea333406885f914b9034621580c11b16289205ac007008a27542158013004e02ec0688ae701260304122800500b6081405a8a7c81270014009805b0126121c5b140d193aa3f3400940bb808a02ec04384eb02fa4194748800b00021dd43b9877d0e321d5c61f87131cbe0ad406a80dd04be) (q (ReplayFast.packedGroup 6 0x2e3400b8003007a2e240938b1c807b005c5a190511819000e02c800f171a005c001803d20a201345e6403d809a2cba00bc149001e016400180850136007c09f802f1dce0f2c20b8601015e176c148804b00d200f47a18373002e0a1c41f816902ce09bc0f3854918ed00f62da851718523f74044402f803e33b436d8c3f1bb62e1a007c00f003f000c57340199832364c5f7400f825a2e3467686db187e1fa45b9400380b2003c0018057007a1ed40a4400f801e2e140018e270db630fc5c585f7151a2e32007c01f0006140c0178073011e04b400c817301321ba436e800f01962b42007c00300e6007c096801902e6026437486dd0a0602740ae800f19262d640a590090145003e281809d02ba003a04ec5031bfe112c0018073011e04b400c817301321ba43ab803d013a0e545e7409d80e6023c60a8413003e04b460e80190a06000c0b980990dd61d9421c841717de3e4460c8f3116920a1c12e82391b9500660478073005e140c00f800300ae027400c8ad10a36032e79080a304b2032c6ba8ab31572058c34b816c81973a1c1338ab919262a6200cc5031ece055c6ff8fa91c6e18e43d086650032032c4d88465074a038c29c8c1481c71994486814b01c605745c540e38a722eda04ecad3183a305c0ae81571f5238dc5dc87a113620542047c0730a06007c001812d011e3d9c6ff8639138e1b6c61f809902e638dc06584651c6e00641d2851d025a1b945c64099939e36dc20a8c16811f04b4039800300ae00f43da80e280e7007c34f402f807a04cc04e80030226007c36d8c3f151a04b434f80e2803f007c04783cf1711007e01780730006042c00f8099025a2f7a04cc003007a090472886d50dba389c369801f021601cc1e18c0f17de30741d78099026a3052071cc1720d62b4a047cb67005f01cc00181230a0600bc0718002805f04b4047812f079230740178bf0825f04b460d4123990a04b4608808f882a0a1c0914073848e000c04783cf00e5048e01e89c110aa1ba436e87571ff635d2047c00316ce321420a828720fe2e143e98b1d02461fda039c01f1711000e02c860300060162013c7a70d85000e039812d010a009c4cd8bd107a240dc716808f182e112c48a8bf100063044132814d08fe23d463284c90b4101ce042802713322f3c1e88072810b06445c54073800630746078bcf083640dc7168439182a112c26d4003807a01cc7598d43083602140018beb21363052001ceb31a86106c0428b8b00e600f42d3812f1e420a1c13287b50006018c560412f8a0600f40978f66810b140c01e8c1d182e2f4475882651ea61b8c3e5851d19c62b4c28785ca804f25bc0a480270c0a054c0b78027025a41440b08b49010a316c5f7416f832230620b0c5230dc9056e1c88257025a02bc148861d1709054e301802682a3052c4864149825a2e320a3c427206105160ac8d66827317dc5c540ef8f2603ba071c24118661d0c2258dff1e41033e2b88b0a807735fc565402f80763ac436f86d70db61d8461f826500ae02440178daf1d160a0c14080e3070a099465082151a4e394c067823f0fd504de0b0903a8257103c01d80c51d1205fc1b286e91ffa2e0a08ac0c5025605d408a41359e4205e4568412f8ce633ea096c5fd00b1049e2938d448017002c6b940b3816a3a9a042c0b30109048e34b826f02c60ddc7f240f58a4e08ec49340b58092359c07a81cd1ee5026620d8503013237fc07d85b9016904862208b00821700d44e382410dea394207dc099091e0de207ac3cb17e903ce82780b081d717ec1ee8eb281cb13d42448d591e0d03761c485e51dcd02568278d948027345c00940618b4e0a1c20a837104c614ec3dd8f170e4a1c8c0be817b199a30fc3b785c7049e31647af84f90a3e01847918d230ac5004e7168f530c7a0f446b38c5100a20254009904f0aa6118c13681fd0406110c058816b0116106407282c103520bfc24b40d98522242206ac3ef0dd237aa053cf33014e0482064c2870191021602584af079601a47a48ee71de203ec04240c998da22ca061d02f0cf62be205fc2870b4e13e42e382d7054a385c3a58e3e817704dc06c40b588ba3532015c443005502ce013841909fa38ba053cf3300a60f0c14e8ea90d1a11bc2a6846280e73d740134039800e275401c80731639024e7718b8a80e725bc002c0fd000900e600081ad0bb601641ea81871d6607bc0d1828700e5001601c805704723382000c005147a00045c4404586e205d40978092800300040228f13014e25bc01d909c814f260c5d28a8d04820a1c1b88dc880030114789804f012a176c02c8c51015602d412c800117da030c5da400196ce316c0008bee81270b746d440459e2606b42ed8045014e02cc049828701762a343778cef017e2ed482180c38a76306205fcf13175a410c3dd8bf681773c4c4bf898d208614ec4d040b381aa2a3c0ad80dc814f011478981ad0bb6029c04980bb208602ca05dc287151a090437786eb19de1d941538f9106e22eaa059c999021e262a053c0ab0c0d01ce14888ac808b176c0d680731e26011407980c30a76410c0754045830e02ea002ca3d008a0014053907f12dd029e4b28b2f18da00ec08540a1969225942b88b2e808b02542ed80491f9a011462880b504b22e2420a80a7050e08ec32d8b72808b001406480492082) (ReplayFast.packedGroup 6 0x1fe223838312a501f60c485b680f70f0c76d406780ce0c1203cc097083a0de200dce3d0036004203bc001084e01dc02c8ea1033a34840ca8f8103261294096828e80ef37dc27f819309ba1a9c0968ef91f0101ae01a8d0b0dc61b7c67786d7054a2b1c03c40639aea1bd43814061809e025c2af405d883a025c139405b883a350a02bc5e71c3603aa010c02103363d3c1b18d4b156a0a3a022c605004d010e165806b0435010620e819b004204f40aa8d4a8077016401cc41d000100162138419000900be09b8fde804f058c28186931a7e368c1bf848d005e009c0e9403783ae0cc4261402f82c61afc0eb8f191cd9007e03a81088033240405c83230436046c1138030802f1074111895280271e9c35683671a950046037814e801f086c03581a51d8d000e0a184551f561e2436b86f7008608e407e8db5000500366208c6880130e2c361866900ad001e04b81be8003000451e40058002021a001c037001100060028b8500b202bc00280030292001c0d6801100723c4c000800f003216fc00f801318a2061c75383d51ec209640068eb301ee01145d94013815e00140018149000e06b40848011003e00e47898287003200042be812d05222d9c030897d01fa2242007c01100b2004c0078187005e00ec00f898300220164009803b002e007e0028003015e00e47998000802f00ec01780590026003c08c801f002e2e9201dc02f00b2004c00781190022061c0968bd113362ee4028878b002e2c3a017c01100260164280800f02320e4402e401786e20504017400f80b2004c008800f0c0a0002007c01300b2004400c812d15a6003c5f880b300b618144cd80170ae2306a007c485002600440968115001e023439980170256266a009c013025a001400180af000e3042017c17d01fa0b747a04013825a00146088011003204b40028ddb050e1bbc0178cef15961eec5d8803b1dfa3b8c009403b807600144b8403b802200140a28ddb0dd21c1401d403d809e369a017c0c50ae50066017801903c2001400180af00720aa2017c0051709007e05780050006001a00cc01900f60042000c005000602bc000800680332d242fb8013800a000c0578b4300722d2a004c0fd01ad00160968b8d003e001424181751b521ba43828b5e800b2a9c00280090026024c58e4013800a176c0088041028a25ba002c2870bb60024008849d015e004c0028aa7052225bc0a28b5902b60ab45b3825111ad00160098005003d004e0048b1c801b2ae45598ac115a21d9c0304009805e007c0d68011093a00240928d668013003424e8257025a00bc00f81ad015e042400980091572255422a80fd050e0362004c013003e05d400c8009007a3fd200cc01f0026105466b4013801a04b4017801f002e266c3798ad2801b01642fe849d00b2004400f81ad005e02ac79980af014e004c00c8063001a2b3c0878ac080c7045c00f405f8c2e124c02f80db09b1017e24980578cce0de2026c6190b7a356a00ccc1d00322662017c02f00223bf45b3812d00b23ccc5c4801f093a01045c680a713c62dcc6c9896e805f004477e812d005e010600f8b8b171a017c5ac402f8722127412b812d0022007c0d680af04e231445c6829112de0424143802e803f010400f8b8b0c02016200fc01f171101060a4801115ce013402b804120c20126024896e8083010400f80590c0a2ed202bc2870b4e10540968091015e2a3437487390522201a026c04100220164573801f090611fc02b8ee3151a1ba43778ccd19de1e4405f8259015a32340af8b2c8083004402c8ae7003e40bc3d98c3f151a01040268063090611fc02bc057204a01fc4ca4063a05e1ecc61f8a8d082a004402c849d01221cdc6d080630896095c7ab80c280c7018c4c1898b00a23aa2031c0b51c5a2f02020d02f0f661dbc27c8c3f151a1ee4631867b050e169c008805915ce007c048804f207626ec094804100ae120c6d0896f1712418c5b94057959e255456683d50d3d013602c80110122015c4b28da1204a120c54c401f80e601dc00f810f001d007e0a4801f0022018c0968a230ec6333403e867b16b2331c026808880fb169c2be8fe30b8e09642348c8d01e1007e00f801100b2018c048902502920fb4241847f157240dc566401f8022018c207812d0122007c03e8d67204a057c5698e33177101f609685711335007e00f8a2280ef01cc096801100ee02140478bf11782169c29185dd158619ec12c807d1755023e0088059016a02242b880170efe3b8c12c8c8d165d022609685bf0022266c4c185a70a461154561802d04b23234050408580ee01cc2be801100b22bec57a8ea7019e257203bc011025a15f402c849d00ee2dca039cb8b00d3180c02c405792ca02d459d404d8afa00440578eff04a60a44064401180062752006c04d001a1054008804d8906169c20a80d507b600243848ff4808330fc20a809108fe3614255800d099602da01ecc391b5100460088b7c805f03f422a8908803f0e4c3b14017825a2f42007c12d161d000e001896f197a007a005c57d0482094c4464003825a2e3402c80030c020212001c00300b2003c1e58eb3007a007c09f8017005e306c5a58c170016126201ec00f00b20b7c5e8800f00b20b7c00f8017082a2f345e58b2f02fa0a1c12e823b1b95000e0078059000640140208b668007))) (q (ReplayFast.packedGroup 6 0x33a018c0a3008100ae004805880271114008400b81820342004c00b00da02844b7801318da094c01881ad001211a45478043073622ec0288333021200ac45a4051802611a403482768087014403680430745004e00989d500da00c40d680a100a5004e3018b8b014225bc1328089037a004c5b94089971201b601880a112de01b4004851d0a1a3ccc58e407d812e0222000c07d0001006600080970031005e00b8000802300440004067812e019a075c21b0001006e04b801b000101e603c800080b7016c0004007800e0002030c0610001017602e800080bf025c02f40e98a320002072c0970711038e04b821e81bf311400040dd8646000200ec0970039036e04b83d881b338a400040d78772000206ac1f50001033e04b8ae0819b129400040cb93220002064c0e90001031622380008183030400040bf9f42000205ec65d000102e670d800081671f6c00040b19a3e0002053cc7d000101960328000813f352c0004095817a0002049c953000102060c7800080ff108c000406f80de0002036c9d50002025c54783cf0012107471d85410a7e3dc425b85fb0a6a02c2018cae7001601b4799803080db00042678b7300121474050896f171217f4120806d171901ee26380ee80db380c7c8400b814225bc00589d480a73bfc0594043800238ec004863d0aa201e4258844100d2145402180410935010e547846900d23eb2005c00b006b18145c4400b801606f409c800b037a39243018c1c801700d40058b88806b0004004853f079e14742fd858b205a2fc40498bee801700042be800b0bfa133c5f8401380020f0c74b80350012147404f86e318e6338c13f85c5137e16942228078801700042be8075001214741208093099e2fbc2a5807b1676175400940098c0a002400584370d19002e0008f53099e002421b890b12de141c30180b90212002a018c06906a5002630180088057034c446402180860002009c25d1161003e17981008013000471d83cf1ea6002400780510101003e0008e3b079e3d4c004800f04ee11a4040400f812e000420e85fd1c760ea41e78f530012094c00780bd12a6086c11382c3006232545fd80a90055003e000841d0bfa38ec1e18009079e3d4c4b7806d00420b041be828f1a96004c0078ca904f2014c3208e6100fe009c05c888e80ff025c079400f800210745478f9b06a60564020800e80a7025c7bd80a68043000420e8023192a0b340098020805732a413c80c28043000484a80be8027025c349863901e5002600085fd1c760f3c20e80531cf6002400980230042325404a802b00fe01b448282cd06560cd405fcfbb0d860da46a5407f8002025c20e807e805700ac22181190199025600082111af6076c10d402180020b0c1588d7b0435004e00080091cf6014c71d83cf0bfa10741e1822f0026008c01080a904f6010e48c890504350086000841d0042111c62b8d7a8047010c00040218002025c166806d094a08c45fd8382802700040048e7b00a617f471d83cf083a0f0c1178f530586086c0118d7b120a11b405f864104f62a3c1fe86c30026025401780b28027000403c82ab0241002600080971cf617f471d83cf083a0f0c7a980df20fa325c026906904aa0bac01080c51c3a09ec0048001151e39ec2fe8e3b079e10747a98c990d86004c03b80b2818b000402685fd083a086a026c00100da08844a940218002025c77f8c9720fa08cc20e896f05860bac17282ef051e086c6a580551c3a096406280c90042013403380cb0d263a8a065c0970d860cfc34d84d702520de42d2826b1712281c20689ec8193000404b841d001e0464827855301621ab431c86c2818b01dc02281d70672154c84340c3919e22c4468858517110206040896e817f014c344400b92de002c5c440b9836e02dc5c481bd01fa2bea05bc0fd138502d600086ff12a502ce4b78b8902122b9c5ac8241203203f41b8907d21262252035c00104ca28540b98d15017a352c4b7805504fe01aa038c001012e108c74b902d1c361f6c2228070813b22a404e888a815f025c356866703010296445889b0372225204ec1bb114901ee2a5853f04a501062fe80010c06067403b804d019a02740b5807b008225ba03dc00100ee137a020c0010c0a13ec71d804100ee01d474780a500f63bb41d88c6d117d01ee000807700f60c2456e40a58002010427d8e3b00ea3a3c3028077014a11a4084832f18da22f444681bb116d0296000807509f638ec30280411dda31b4000804109f638ec7478605033a01dc45e80af014a3c2a057c001084e067c84a88ab036622da052c097117e0c1c14782c3045608b40838383111a02940dd88b1116e0cb435f88b51182069c461409d8002109c054801518fa111c6a986051ace25bc5c2804100ee2a9c573813118da2282020d03b000201dc02081248137026c04e40a780ce0cf2051c041000102860e58000813b051c000409b8002026c24a80590bce01e204dc0010336109c6a540999f1a0002026c0970c2e013202bc0970002001c27a842700be16f4026808501ca1abc664402981322e1c00080970052026c1c4839100ad00a603b80288137000404b80dd01fd02666058077160d025e04b80008127099461b4091879625ba047c09b00ea0202046c03b0871022608885cd05da0de2043c62f0c9d021630c861108c9) (q (ReplayFast.packedGroup 6 0xec04a400b8056002a006c02b179d00260048058800b001460740098c0a006c5c480070022003c0048603000a03f4006820d141100260078007002200240d68603027e014c031400f802206b40328027001e0064016400f8c06000c01c8065002206b400f8005005e00440d6800f02d226f413c88a2801f0014007800904ae00bc01c8065012a00440d6811304f2232444788d1036a168c45187d502e2047439e88c7004a034c46983371189003e017803900ca02540388009002206b4007800505d2095c0018279118a2324069888e801f3f74007402f807200440d6804b00e217f4014c065018a03ac6a98fdd00b9009e002803900ca00440d6836b006213ec04c8169137a027400fcfdd0bfa03aa00ec00515d1006630080188027004c02c400b96d200160108007000a002c09489d51aea1b7c6438069002e2e246348b8a802f181402c401584ca0a82009c00915e9002e0008005003e002c00a801180b20024000801315e9002e0058059000a005c0088893199e223412080348023005c4458011062a1aec44a4011802e0044000869315e1005e0088059001200e400081030a0218142fe808d113612fc05f848d007a02543d38899113e131c584401180b2002400085010c0a17f404680a5017e1aec25f8fa5091e005a005c0ad0022002c45180590002275400a80091dc22bd200ac0fd00090046447800b80d2000a003c06900590006034802b16ce0004060400580d200ac0058005007200045e785030196005403b89d5157201ac5e5400580b200140328039018a01c469785fb01d6354c7ee807e800b019401c80050192140404680111fba03aa002c50100e2019401c80c5012a01a4016808d00a200140748033000e09e4025801d00ba00446a940078006233446588d5098e2e1a002c069000600b400380050bce022c6a980850b7a021c13d85130185008e00080588043006c02c40198072024c04a8049015231ac00c801d01ae047c06e401380022b9a008c043001200e41b080bf00e2179c07280fb01b900060088603002601c40018001035a12740148015007201dc02d809101d2019406280331a5e140c004802f1dda09e47ed892d1256131c498401580921e2a008c6030002016c0098d2f004e0194048805f007201dc07480c500e200cc28180cb035a00245c4802d0006019c6a9827b00223bb47ed8293126224a403d892a8027000400a860100b600240098360802b0004004802d00422754302808e80030114000851d002a010406c802300aa0904157404180ee000402089d501561804004803900f901065c280010a3a35ac09d8aa6802b0004300807700ca036401c8009002a012c03e401580ca036401c85f700e2031404580950102036c16785cd00f100065c28001002a182a000c0010156182a000c0410002180c5a440018012095c0208047006a15f42938603181e3af40f58a6701ea141c5db87550eb6020c0268d35126630ec37c8c63000202ec5684045971601062df801513aa099465d403d888a0352011c60117110086005803d008a00f4005805b0c0a0046016827b001600e403b80bf012603140758d5303b600441b0804b00ba008466e820a8023024c01c80eb045a025401180111bea010201ec00b008617ec02d8361005d00de01689d4805f037c025802e806717b4057402f80de01b2016c01500b1006e0048b66802b181400a8009007200b4019806500e2012404a80a918d6369c00e816501ba00bc003801b0bce015a00dc03d009e006a019c02d006600f402780370037010c00d403780120d84280808c8067005400f8ae7010631b480c402d802a0024019802f006200b46368083006e03f412b8111071e0ec44934037803e2232019c5fd00663bfc81d804f002a2e2c0048039000600c4030836102d62e241208037011600640668089117100de00f800906c200e404f811f00f2169464581ab112d00ce81d804f002a00e40328071012a17f40188018805f000c13b8c6b01420122016c03900ca012404a80c5015231ac00e8fa2802b2e2c004801516ce00bc5c28b1d08aa00b42fe8b8c805f00cc01780090a0e025c046402fa076013c01c806500e2025406285fd005d00ce03b804300c100be6a981c700b9005605e80090072000c01781650f16140c058805b01463a0c00a8033009202041b080930bf609fc045803700ea112c0eb836b0012029c1ca8b66814f40e43ae40a198da020c458406d80da017201bc093018e00e4011808b00ea03742818036800709640508059191a000c12f8b1c8007028412c8c6b009202b46468009164a2dbc2e0815f02ca2c345c9803100062e62042c00709ea002400285bd0d26021466440a381f2010c01340a19e36275200ec2c501da039c00e805d03ee038a021c0430171021e0438c951991025e302836081170b0c18f40718072019405340219aa60082028c09100e1004e01c80770a0617dc009805080eb01d4086408980ea0952041c07504a5017602e896e80ff022c4b7406f820a25ba036c24b12dd012e025896e80cb01944b7401b80fe006a02fc59101690016002805e804b0c34012401180fe004202ec0650105014e0db80b704ca1b240d5404180de00e402040438bce010a009c0130165014601c85f700ba00440118c9c808702e4059806f007217ac020c3c1088a) (ReplayFast.packedGroup 3 0x4a00240008003009604b400a4003800e000c0a680010006007409f80068007003c003800100060014005801b0022004c274801f007d002e0058005804e001c0158d750dc633bc00c40038136005c0348007004e2e24010800515a2003409d8d750dc633bc0018018804301a400180070042008c29180288057001c03480e080533c940ff401f8ea2007a007c173001d009e13f8024801f009c007402580120092013c0650013005c03985bf006e01cc0048b88800f001c4ea4015807600a2004c009002900960388058803f00240e0401b80562f2a00cc009054900460158b2e801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23005 : (runProg 6 (evenMask 217) (s23005,get4 s23005 0) p23005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h74 h85 h88 h102 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have u24 := (R (R (R (R (R Z7571 u21 21) u44 44) u85 85) u88 88) u108 108)
  have good : Claims4 f s23005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3990 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R Z7016 u44 44) u108 108),Z921,Z921⟩,⟨Z1958,Z7803,Z1958,Z1958⟩,(R u120 Z2897 120)⟩,⟨⟨Z187,Z4656,Z187,Z187⟩,⟨(R u24 Z1154 24),Z7168,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u37 Z2284 37),(R u128 Z3186 128)⟩,⟨⟨(R Z590 u44 44),(R (R Z4886 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1496 u89 89),Z7463,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u128 Z2475 128),Z3439⟩,⟨⟨Z742,Z6837,Z742,Z742⟩,⟨(R u128 Z1651 128),(R (R Z7609 u21 21) u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2651,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z7076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1996 101),Z7837,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4752 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z7321 u21 21) u85 85),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,Z2336,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z666,(R Z5363 u36 36),Z666,Z666⟩,⟨Z1526,(R (R Z7496 u21 21) u85 85),Z1526,Z1526⟩,Z2551,Z3539⟩,⟨⟨Z771,Z6878,Z771,Z771⟩,⟨(R Z1759 u102 102),(R (R Z7630 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 Z2692 120),Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1008 24),(R (R Z7102 u21 21) u85 85),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4794 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z7363 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2380 u102 102),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u10 Z683 10),Z6738,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1550,Z7540,Z1550,Z1550⟩,Z2581,Z3593⟩,⟨⟨(R Z801 u8 8),Z6938,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1817,(R (R Z7734 u44 44) u108 108),Z1817,Z1817⟩,Z2762,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4368,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1109 24),Z7146,(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R (R Z2165 u74 74) u108 108),(R u121 Z3136 121)⟩,⟨⟨(R u27 Z524 27),(R (R Z4823 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1404 27),Z7408,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2433,Z3376⟩,⟨⟨Z712,Z6795,Z712,Z712⟩,⟨(R u91 Z1591 91),(R (R Z7586 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u59 59),Z3642⟩,⟨⟨Z883,(R (R Z6985 u44 44) u108 108),Z883,Z883⟩,⟨(R Z1870 u108 108),(R (R Z7769 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2829 u56 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z7024,Z928,Z928⟩,⟨(R u37 Z1962 37),Z7815,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z191,Z4728,Z191,Z191⟩,⟨(R Z1174 u21 21),Z7299,(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u101 Z2304 101),(R u128 Z3195 128)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4970,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1501,(R (R Z7469 u44 44) u108 108),Z1501,Z1501⟩,(R Z2483 u108 108),Z3449⟩,⟨⟨Z752,Z6846,Z752,Z752⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2673 u36 36) u56 56),Z3745⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z7086,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2000 101),(R u57 Z2952 57)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4761 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z7327 u21 21) u85 85),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R Z2351 u38 38),Z3251⟩,⟨⟨Z671,Z5448,Z671,Z671⟩,⟨Z1536,Z7512,Z1536,Z1536⟩,Z2558,Z3550⟩,⟨⟨Z775,Z6890,Z775,Z775⟩,⟨(R Z1763 u102 102),Z7695,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u37 Z2706 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z7124,Z1025,Z1025⟩,(R u121 Z2109 121),(R (R Z3074 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),(R (R Z4804 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z7375,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2389,Z3322⟩,⟨⟨Z687,Z6745,Z687,Z687⟩,⟨(R u27 Z1559 27),(R (R Z7549 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2585,Z3613⟩,⟨⟨Z806,(R (R Z6946 u21 21) u85 85),Z806,Z806⟩,⟨Z1850,(R (R Z7748 u44 44) u108 108),Z1850,Z1850⟩,(R Z2778 u38 38),Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4444,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z7152 u44 44) u108 108),Z1114,Z1114⟩,(R (R Z2169 u74 74) u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4838 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),(R (R Z7417 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2439,Z3384⟩,⟨⟨(R Z719 u74 74),(R (R Z6807 u21 21) u85 85),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2626,Z3661⟩,⟨⟨Z898,(R (R Z6994 u44 44) u108 108),Z898,Z898⟩,⟨(R u37 Z1881 37),(R (R Z7776 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u120 Z2837 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4008 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,(R (R Z7055 u21 21) u85 85),Z933,Z933⟩,⟨(R u37 Z1972 37),(R (R Z7821 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4737 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7307 u21 21) u85 85),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u101 Z2313 101),(R u128 Z3199 128)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5072,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1507,Z7477,Z1507,Z1507⟩,(R u121 Z2516 121),Z3472⟩,⟨⟨Z758,Z6861,Z758,Z758⟩,⟨Z1712,(R (R Z7619 u21 21) u85 85),Z1712,Z1712⟩,(R u120 Z2679 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z7091,Z985,Z985⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2974 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z4784 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1344,Z7343,Z1344,Z1344⟩,Z2356,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z675,Z5498,Z675,Z675⟩,⟨Z1541,Z7525,Z1541,Z1541⟩,Z2564,Z3572⟩,⟨⟨Z784,Z6895,Z784,Z784⟩,⟨(R Z1788 u36 36),(R (R Z7712 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2722 u21 21),Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z7133,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u10 Z2126 10),Z3105⟩,⟨⟨(R u10 Z472 10),(R (R Z4810 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1396 27),(R (R Z7380 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2406,Z3341⟩,⟨⟨Z691,Z6769,Z691,Z691⟩,⟨(R u27 Z1566 27),Z7555,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2589,Z3619⟩,⟨⟨Z826,(R (R Z6961 u21 21) u85 85),Z826,Z826⟩,⟨Z1857,(R (R Z7752 u44 44) u108 108),Z1857,Z1857⟩,Z2784,Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4544,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R Z7156 u44 44) u108 108),Z1140,Z1140⟩,Z2214,Z3155⟩,⟨⟨(R u91 Z555 91),(R (R Z4857 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2460 u44 44) u64 64),Z3390⟩,⟨⟨(R Z723 u74 74),(R (R Z6812 u21 21) u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u24 Z1620 24),(R (R Z7595 u21 21) u85 85),(R u24 Z1620 24),(R u24 Z1620 24)⟩,Z2639,Z3670⟩,⟨⟨Z906,Z7004,Z906,Z906⟩,⟨(R u101 Z1895 101),(R (R Z7780 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2850,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4021 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z7064,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1986 101),(R (R Z7827 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4743 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1203 24),(R (R Z7313 u44 44) u108 108),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u101 Z2322 101),Z3209⟩,⟨⟨Z643,Z5165,Z643,Z643⟩,⟨Z1516,(R (R Z7492 u21 21) u85 85),Z1516,Z1516⟩,(R u121 Z2529 121),Z3489⟩,⟨⟨Z763,(R (R Z6866 u44 44) u108 108),Z763,Z763⟩,⟨(R Z1737 u38 38),(R (R Z7624 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u120 Z2685 120),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),(R (R Z7098 u21 21) u85 85),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R (R Z2059 u72 72) u102 102),(R u121 Z2978 121)⟩,⟨⟨Z343,(R (R (R Z4789 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7355 u44 44) u108 108),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2374,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z679,Z6728,Z679,Z679⟩,⟨Z1546,Z7531,Z1546,Z1546⟩,Z2573,Z3578⟩,⟨⟨Z793,Z6923,Z793,Z793⟩,⟨Z1812,(R (R Z7716 u44 44) u108 108),Z1812,Z1812⟩,(R u101 Z2738 101),Z3814⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4344,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z7138 u44 44) u108 108),Z1095,Z1095⟩,(R u10 Z2137 10),(R u57 Z3112 57)⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1400 27),(R (R Z7398 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2429,Z3359⟩,⟨⟨Z705,Z6775,Z705,Z705⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2593,Z3635⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z6966 u21 21) u85 85),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1866 u108 108),Z7761,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2804 u102 102),Z3860⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4628,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1144 u85 85) u88 88),Z7161,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R (R Z2221 u108 108) u123 123),Z3175⟩,⟨⟨(R u10 Z567 10),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1470 u25 25),Z7450,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2465,Z3417⟩,⟨⟨Z729,(R (R Z6816 u21 21) u85 85),Z729,Z729⟩,⟨(R u128 Z1636 128),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R Z2645 u123 123),Z3692⟩,⟨⟨Z911,Z7010,Z911,Z911⟩,⟨(R u101 Z1901 101),(R (R Z7797 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 (R u120 Z2890 120) 128),(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3992 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R Z7017 u44 44) u108 108),Z922,Z922⟩,⟨(R u37 Z1959 37),Z7806,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z188 u72 72),Z4664,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1156 24),Z7170,(R u24 Z1156 24),(R u24 Z1156 24)⟩,(R u37 Z2285 37),(R u128 Z3187 128)⟩,⟨⟨Z596,(R (R Z4895 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1498 u85 85) u89 89),Z7465,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2476,Z3441⟩,⟨⟨Z747,(R (R Z6841 u44 44) u108 108),Z747,Z747⟩,⟨(R Z1653 u88 88),(R (R Z7610 u21 21) u85 85),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2656,Z3719⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4040 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z7080,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1997 101),Z7844,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z272 u38 38),(R (R Z4753 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z7322 u21 21) u85 85),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2341,(R u128 Z3240 128)⟩,⟨⟨Z668,(R Z5375 u36 36),Z668,Z668⟩,⟨Z1528,(R (R Z7497 u21 21) u85 85),Z1528,Z1528⟩,Z2553,Z3545⟩,⟨⟨Z772,Z6879,Z772,Z772⟩,⟨(R Z1760 u102 102),Z7688,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2693,Z3784⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4204,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1009,(R (R Z7103 u21 21) u85 85),Z1009,Z1009⟩,(R u121 Z2100 121),Z2998⟩,⟨⟨Z352,(R (R Z4796 u8 8) u72 72),Z352,Z352⟩,⟨(R u91 Z1380 91),Z7371,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2381 u102 102),(R u128 Z3313 128)⟩,⟨⟨(R u10 Z684 10),(R (R Z6741 u44 44) u108 108),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1552,(R (R Z7546 u44 44) u108 108),Z1552,Z1552⟩,Z2582,Z3596⟩,⟨⟨(R Z802 u8 8),(R (R Z6939 u44 44) u108 108),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1845,Z7735,Z1845,Z1845⟩,(R (R Z2774 u38 38) u56 56),Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4392,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1110 24),Z7147,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R (R Z2166 u74 74) u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4826 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z7409,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2434,Z3378⟩,⟨⟨Z713,Z6796,Z713,Z713⟩,⟨(R u91 Z1592 91),(R (R Z7588 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2618 u59 59),Z3644⟩,⟨⟨Z887,Z6986,Z887,Z887⟩,⟨(R u37 Z1878 37),Z7771,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2830 u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4000 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,Z7025,Z930,Z930⟩,⟨(R u37 Z1969 37),(R (R Z7818 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z192 u72 72),(R (R Z4733 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,(R (R Z7300 u44 44) u108 108),Z1193,Z1193⟩,(R u101 Z2307 101),(R u128 Z3196 128)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5058,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1503,(R (R Z7470 u44 44) u108 108),Z1503,Z1503⟩,(R u57 Z2490 57),Z3463⟩,⟨⟨Z753,(R (R Z6849 u44 44) u108 108),Z753,Z753⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2674 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R (R Z7088 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2011,(R u57 Z2953 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4768 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1307,(R (R Z7328 u21 21) u85 85),Z1307,Z1307⟩,(R Z2353 u38 38),Z3257⟩,⟨⟨(R u10 Z672 10),Z5482,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1537,Z7513,Z1537,Z1537⟩,Z2560,Z3551⟩,⟨⟨Z776,Z6892,Z776,Z776⟩,⟨Z1765,(R (R Z7698 u44 44) u108 108),Z1765,Z1765⟩,(R u37 Z2708 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4252,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z7128,Z1029,Z1029⟩,Z2117,(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),(R (R Z4805 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2392,Z3326⟩,⟨⟨(R u10 Z688 10),Z6765,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1560 27),(R (R Z7550 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2586,Z3614⟩,⟨⟨Z810,Z6949,Z810,Z810⟩,⟨Z1851,(R (R Z7749 u44 44) u108 108),Z1851,Z1851⟩,(R (R Z2779 u38 38) u56 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4448,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,(R (R Z7153 u44 44) u108 108),Z1115,Z1115⟩,Z2170,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4842 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R (R Z7418 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2444,Z3385⟩,⟨⟨(R Z720 u74 74),(R (R Z6808 u21 21) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1606,(R (R Z7592 u21 21) u85 85),Z1606,Z1606⟩,Z2630,Z3663⟩,⟨⟨Z901,Z7001,Z901,Z901⟩,⟨(R u37 Z1885 37),(R (R Z7777 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2839 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z7058,Z934,Z934⟩,⟨(R u37 Z1973 37),(R (R Z7823 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4738 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1198 u85 85) u88 88),Z7309,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u101 Z2316 101),(R u128 Z3200 128)⟩,⟨⟨Z618,(R Z5078 u36 36),Z618,Z618⟩,⟨Z1509,Z7483,Z1509,Z1509⟩,(R u121 Z2519 121),Z3475⟩,⟨⟨Z759,(R (R Z6863 u44 44) u108 108),Z759,Z759⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7620 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u120 Z2680 120),Z3758⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,⟨Z989,Z7092,Z989,Z989⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2975 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z4785 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7346 u44 44) u108 108),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2361,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u10 Z676 10),Z5796,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1543,Z7526,Z1543,Z1543⟩,Z2567,Z3574⟩,⟨⟨Z787,Z6899,Z787,Z787⟩,⟨Z1797,(R (R Z7713 u44 44) u108 108),Z1797,Z1797⟩,(R u101 Z2729 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z7134,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2134,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z475 10),(R (R Z4811 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1397 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2415,Z3351⟩,⟨⟨Z699,Z6771,Z699,Z699⟩,⟨(R u27 Z1570 27),Z7559,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2590,Z3620⟩,⟨⟨(R Z827 u72 72),(R (R Z6963 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1860,Z7754,Z1860,Z1860⟩,(R u120 Z2790 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z7158,Z1141,Z1141⟩,(R (R Z2217 u108 108) u123 123),Z3158⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z7438,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2461 u44 44) u64 64),Z3412⟩,⟨⟨Z724,(R (R Z6813 u21 21) u85 85),Z724,Z724⟩,⟨(R u24 Z1623 24),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R Z2641 u123 123),Z3689⟩,⟨⟨Z908,Z7006,Z908,Z908⟩,⟨(R u101 Z1897 101),Z7784,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2858,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4022 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z951 27),Z7072,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1987 101),(R (R Z7828 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z247,(R (R Z4744 u8 8) u72 72),Z247,Z247⟩,⟨(R u24 Z1206 24),Z7315,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2325,Z3211⟩,⟨⟨Z645,Z5171,Z645,Z645⟩,⟨Z1518,(R (R Z7493 u21 21) u85 85),Z1518,Z1518⟩,Z2537,Z3491⟩,⟨⟨Z765,(R (R Z6867 u44 44) u108 108),Z765,Z765⟩,⟨Z1752,(R (R Z7625 u21 21) u85 85),Z1752,Z1752⟩,(R u120 Z2686 120),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1002 24),(R (R Z7099 u21 21) u85 85),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u57 Z2067 57),(R u121 Z2979 121)⟩,⟨⟨(R Z347 u72 72),(R (R Z4790 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7357,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2376 u102 102),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z680,Z6732,Z680,Z680⟩,⟨Z1547,(R (R Z7532 u44 44) u108 108),Z1547,Z1547⟩,Z2574,Z3579⟩,⟨⟨Z796,Z6924,Z796,Z796⟩,⟨Z1813,Z7720,Z1813,Z1813⟩,(R u101 Z2740 101),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4348,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1106 24),Z7140,(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2148,(R u57 Z3117 57)⟩,⟨⟨Z512,(R (R Z4817 u8 8) u72 72),Z512,Z512⟩,⟨(R u27 Z1401 27),Z7401,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2430,Z3372⟩,⟨⟨Z706,Z6777,Z706,Z706⟩,⟨(R u91 Z1584 91),(R (R Z7582 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2594,Z3637⟩,⟨⟨(R u65 Z859 65),(R (R Z6967 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1867,Z7763,Z1867,Z1867⟩,Z2806,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4632,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),Z7163,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R Z2222 u123 123),Z3178⟩,⟨⟨Z570,(R (R (R Z4863 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨Z1476,(R (R Z7454 u44 44) u108 108),Z1476,Z1476⟩,(R u128 Z2469 128),Z3420⟩,⟨⟨Z732,Z6829,Z732,Z732⟩,⟨(R u128 Z1642 128),(R (R Z7606 u21 21) u85 85),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2646 u123 123),Z3694⟩,⟨⟨Z913,Z7011,Z913,Z913⟩,⟨(R u101 Z1902 101),(R (R Z7798 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 Z2891 120),(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3994 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R (R Z7019 u44 44) u108 108),Z924,Z924⟩,⟨(R u37 Z1960 37),Z7809,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R Z189 u72 72),Z4672,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1157 24),(R (R Z7294 u21 21) u85 85),(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R u37 Z2291 37),(R u128 Z3188 128)⟩,⟨⟨Z608,Z4906,Z608,Z608⟩,⟨(R (R Z1499 u85 85) u89 89),Z7466,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u128 Z2477 128),Z3443⟩,⟨⟨Z749,Z6844,Z749,Z749⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2662,Z3721⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4044 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R (R Z7082 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1998 101),(R u57 Z2950 57)⟩,⟨⟨Z290,(R (R Z4757 u8 8) u72 72),Z290,Z290⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z7323 u21 21) u85 85),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2342,(R u128 Z3245 128)⟩,⟨⟨Z669,(R Z5376 u36 36),Z669,Z669⟩,⟨Z1529,(R (R Z7498 u21 21) u85 85),Z1529,Z1529⟩,Z2554,Z3546⟩,⟨⟨Z773,Z6886,Z773,Z773⟩,⟨(R Z1761 u102 102),(R (R Z7690 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2700,Z3786⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4208,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1013,(R (R Z7104 u21 21) u85 85),Z1013,Z1013⟩,(R u121 Z2102 121),Z3052⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4800 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1381 91),Z7373,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2382,Z3317⟩,⟨⟨Z685,Z6742,Z685,Z685⟩,⟨(R u27 Z1554 27),(R (R Z7547 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2583,Z3599⟩,⟨⟨(R Z803 u8 8),Z6940,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1847,Z7736,Z1847,Z1847⟩,(R (R Z2776 u38 38) u56 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4396,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),Z7149,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z2167 u74 74) u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4827 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),(R (R Z7412 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,Z3380⟩,⟨⟨Z717,(R (R Z6799 u44 44) u108 108),Z717,Z717⟩,⟨(R u91 Z1596 91),(R (R Z7589 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2621,Z3645⟩,⟨⟨Z894,Z6988,Z894,Z894⟩,⟨(R u37 Z1879 37),Z7773,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 Z2833 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4004 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,Z7031,Z931,Z931⟩,⟨(R u37 Z1970 37),(R (R Z7819 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z193 u72 72),(R (R Z4735 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,Z7301,Z1194,Z1194⟩,(R u101 Z2310 101),(R u128 Z3197 128)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5065,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1504,(R (R Z7471 u44 44) u108 108),Z1504,Z1504⟩,(R u57 Z2499 57),Z3469⟩,⟨⟨Z754,Z6852,Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2677,Z3749⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z7089,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u57 Z2954 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4770 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u10 Z1324 10),(R (R Z7329 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2354 u38 38),(R Z3263 u123 123)⟩,⟨⟨Z673,Z5488,Z673,Z673⟩,⟨Z1538,(R (R Z7515 u44 44) u108 108),Z1538,Z1538⟩,Z2562,Z3563⟩,⟨⟨Z777,Z6893,Z777,Z777⟩,⟨(R Z1786 u36 36),Z7701,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u37 Z2712 37),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R (R Z7130 u44 44) u108 108),Z1031,Z1031⟩,Z2122,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4806 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7378 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2398,Z3337⟩,⟨⟨(R u10 Z689 10),(R (R Z6766 u21 21) u85 85),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1564 27),Z7552,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2587,Z3615⟩,⟨⟨Z816,(R (R Z6952 u44 44) u108 108),Z816,Z816⟩,⟨Z1854,(R (R Z7750 u44 44) u108 108),Z1854,Z1854⟩,(R u120 Z2780 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,(R (R Z7154 u44 44) u108 108),Z1138,Z1138⟩,(R (R Z2193 u44 44) u59 59),(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4847 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R (R Z7419 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2450,Z3386⟩,⟨⟨Z721,(R (R Z6810 u21 21) u85 85),Z721,Z721⟩,⟨(R u24 Z1608 24),(R (R Z7593 u21 21) u85 85),(R u24 Z1608 24),(R u24 Z1608 24)⟩,Z2632,Z3665⟩,⟨⟨Z904,(R (R Z7002 u44 44) u108 108),Z904,Z904⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7778 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u120 Z2841 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4016 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z7060,Z935,Z935⟩,⟨(R u37 Z1974 37),(R (R Z7824 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4740 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1199 u88 88),Z7310,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u101 Z2317 101),Z3201⟩,⟨⟨Z640,Z5091,Z640,Z640⟩,⟨Z1512,(R (R Z7490 u21 21) u85 85),Z1512,Z1512⟩,(R u121 Z2523 121),Z3483⟩,⟨⟨Z760,(R (R Z6864 u44 44) u108 108),Z760,Z760⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7621 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2681,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z990 24),(R (R Z7096 u21 21) u85 85),(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u121 Z2976 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4786 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1355 u89 89),Z7347,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2362,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u10 Z677 10),Z6713,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1544,Z7528,Z1544,Z1544⟩,Z2570,Z3575⟩,⟨⟨Z789,Z6917,Z789,Z789⟩,⟨Z1801,(R (R Z7714 u44 44) u108 108),Z1801,Z1801⟩,(R u101 Z2732 101),Z3811⟩⟩,⟨⟨⟨Z88,Z4324,Z88,Z88⟩,⟨(R Z1040 u88 88),Z7135,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u10 Z2135 10),(R u57 Z3110 57)⟩,⟨⟨(R u10 Z480 10),(R (R Z4812 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1398 27),Z7386,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2421,Z3352⟩,⟨⟨Z700,(R (R Z6772 u44 44) u108 108),Z700,Z700⟩,⟨(R u27 Z1571 27),(R (R Z7578 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2591,Z3632⟩,⟨⟨(R Z828 u72 72),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1863,Z7756,Z1863,Z1863⟩,(R u120 Z2792 120),Z3858⟩⟩,⟨⟨⟨Z141,Z4596,Z141,Z141⟩,⟨(R (R Z1142 u85 85) u88 88),Z7159,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,(R (R Z2219 u108 108) u123 123),Z3166⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,(R (R Z7446 u44 44) u108 108),Z1447,Z1447⟩,Z2463,Z3413⟩,⟨⟨Z726,(R (R Z6814 u21 21) u85 85),Z726,Z726⟩,⟨(R Z1629 u64 64),(R (R Z7600 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2642 u123 123),Z3690⟩,⟨⟨Z909,Z7007,Z909,Z909⟩,⟨(R u101 Z1898 101),Z7789,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2886 120),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4024 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z7074,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1988 101),(R (R Z7830 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2946⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4745 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1212 24),Z7317,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2329,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z647,Z5177,Z647,Z647⟩,⟨Z1520,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1520,Z1520⟩,Z2541,Z3495⟩,⟨⟨Z768,Z6872,Z768,Z768⟩,⟨Z1753,(R (R Z7627 u21 21) u85 85),Z1753,Z1753⟩,Z2687,Z3775⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4120,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1005,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1005,Z1005⟩,(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨⟨(R Z348 u72 72),(R (R Z4792 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1371 27),Z7359,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2377 u102 102),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z681,Z6734,Z681,Z681⟩,⟨Z1548,Z7534,Z1548,Z1548⟩,Z2577,Z3589⟩,⟨⟨(R Z798 u8 8),Z6926,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1814,Z7721,Z1814,Z1814⟩,(R Z2748 u85 85),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4360,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),Z7143,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2160,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4820 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R (R Z7404 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2431,Z3373⟩,⟨⟨Z707,(R (R Z6786 u44 44) u108 108),Z707,Z707⟩,⟨(R u91 Z1585 91),(R (R Z7584 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2597,Z3639⟩,⟨⟨(R u65 Z866 65),(R (R Z6968 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1868 u108 108),Z7764,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2824,Z3862⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4640,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1147 u88 88),Z7165,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2276,(R Z3180 u64 64)⟩,⟨⟨(R u10 Z576 10),(R (R Z4883 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7461 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2470,Z3434⟩,⟨⟨Z733,(R (R Z6832 u44 44) u108 108),Z733,Z733⟩,⟨(R u128 Z1645 128),(R (R Z7607 u21 21) u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2647,Z3696⟩,⟨⟨Z916,Z7013,Z916,Z916⟩,⟨(R u101 Z1903 101),(R (R Z7800 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 (R u120 Z2893 120) 128),(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3995 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z925,(R (R Z7020 u44 44) u108 108),Z925,Z925⟩,⟨(R u37 Z1961 37),Z7810,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨(R Z190 u72 72),Z4684,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),Z7296,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u37 Z2294 37),Z3192⟩,⟨⟨(R Z612 u74 74),Z4945,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1500,(R (R Z7468 u44 44) u108 108),Z1500,Z1500⟩,(R u128 Z2481 128),Z3446⟩,⟨⟨Z751,Z6845,Z751,Z751⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2670 u36 36) u56 56),Z3743⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4048 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z7085,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1999 101),(R u57 Z2951 57)⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,Z2345,(R u128 Z3247 128)⟩,⟨⟨Z670,Z5384,Z670,Z670⟩,⟨Z1534,(R (R Z7499 u21 21) u85 85),Z1534,Z1534⟩,Z2557,Z3547⟩,⟨⟨Z774,(R (R Z6888 u21 21) u85 85),Z774,Z774⟩,⟨Z1762,Z7693,Z1762,Z1762⟩,(R u37 Z2703 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z7121 u44 44) u108 108),Z1018,Z1018⟩,(R u121 Z2106 121),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R (R Z4801 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),Z7374,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2388,Z3319⟩,⟨⟨Z686,Z6744,Z686,Z686⟩,⟨(R u27 Z1558 27),(R (R Z7548 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2584,Z3602⟩,⟨⟨Z804,Z6944,Z804,Z804⟩,⟨Z1848,Z7737,Z1848,Z1848⟩,(R (R Z2777 u38 38) u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4440,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,Z7150,Z1112,Z1112⟩,(R Z2168 u74 74),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4836 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2437,Z3382⟩,⟨⟨(R Z718 u74 74),Z6803,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2623,Z3649⟩,⟨⟨Z896,Z6992,Z896,Z896⟩,⟨(R u37 Z1880 37),Z7774,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2836 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4006 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z7054,Z932,Z932⟩,⟨(R u37 Z1971 37),(R (R Z7820 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4736 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1196 u85 85) u88 88),Z7305,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u101 Z2311 101),(R u128 Z3198 128)⟩,⟨⟨(R Z616 u108 108),Z5066,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,(R (R Z7472 u44 44) u108 108),Z1505,Z1505⟩,(R u57 Z2503 57),Z3470⟩,⟨⟨Z755,Z6859,Z755,Z755⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7618 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2678 120),Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z7090,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2973 121)⟩,⟨⟨Z300,(R (R (R Z4774 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨(R Z1329 u25 25),(R (R Z7330 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2355 u38 38),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z674,Z5489,Z674,Z674⟩,⟨Z1540,(R (R Z7524 u44 44) u108 108),Z1540,Z1540⟩,Z2563,Z3564⟩,⟨⟨Z780,(R (R Z6894 u44 44) u108 108),Z780,Z780⟩,⟨(R Z1787 u36 36),(R (R Z7705 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u37 Z2714 37),Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,Z7132,Z1035,Z1035⟩,(R u10 Z2124 10),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u10 Z463 10),(R (R Z4807 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1395 27),(R (R Z7379 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2401,Z3339⟩,⟨⟨(R u10 Z690 10),Z6768,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1565 27),Z7554,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2588,Z3616⟩,⟨⟨(R Z825 u72 72),(R (R Z6960 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1856,(R (R Z7751 u44 44) u108 108),Z1856,Z1856⟩,(R u120 Z2781 120),Z3839⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R (R Z7155 u44 44) u108 108),Z1139,Z1139⟩,Z2207,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4853 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z7421 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2458 u44 44) u64 64),Z3388⟩,⟨⟨(R Z722 u74 74),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 Z1614 24),(R (R Z7594 u21 21) u85 85),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2636,Z3668⟩,⟨⟨Z905,Z7003,Z905,Z905⟩,⟨(R u101 Z1894 101),(R (R Z7779 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2845,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4020 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R (R Z7061 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1985 101),(R (R Z7825 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1202 24),Z7311,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u101 Z2320 101),Z3204⟩,⟨⟨Z642,Z5095,Z642,Z642⟩,⟨Z1513,(R (R Z7491 u21 21) u85 85),Z1513,Z1513⟩,(R u121 Z2525 121),Z3486⟩,⟨⟨Z761,(R (R Z6865 u44 44) u108 108),Z761,Z761⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7623 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u120 Z2684 120),Z3762⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4100,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z995 24),(R (R Z7097 u21 21) u85 85),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u120 Z2054 120),(R u121 Z2977 121)⟩,⟨⟨Z326,(R (R Z4788 u8 8) u72 72),Z326,Z326⟩,⟨(R (R Z1356 u74 74) u89 89),Z7353,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2368,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u10 Z678 10),(R (R Z6724 u44 44) u108 108),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1545,Z7529,Z1545,Z1545⟩,Z2571,Z3577⟩,⟨⟨Z790,Z6921,Z790,Z790⟩,⟨Z1811,(R (R Z7715 u44 44) u108 108),Z1811,Z1811⟩,(R u101 Z2734 101),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4340,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),Z7137,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u10 Z2136 10),(R u57 Z3111 57)⟩,⟨⟨(R u10 Z481 10),(R (R Z4813 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1399 27),Z7393,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2424,Z3353⟩,⟨⟨Z701,Z6774,Z701,Z701⟩,⟨(R u27 Z1572 27),(R (R Z7579 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2592,Z3633⟩,⟨⟨(R Z829 u72 72),(R (R Z6965 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1865 u108 108),Z7757,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2794 120),Z3859⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4624,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z7160,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R (R Z2220 u108 108) u123 123),Z3167⟩,⟨⟨Z565,(R (R (R Z4861 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R (R Z1469 u21 21) u25 25),Z7449,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u128 Z2464 128),Z3415⟩,⟨⟨Z728,(R (R Z6815 u21 21) u85 85),Z728,Z728⟩,⟨Z1635,(R (R Z7601 u21 21) u85 85),Z1635,Z1635⟩,(R Z2644 u123 123),Z3691⟩,⟨⟨Z910,(R (R Z7009 u44 44) u108 108),Z910,Z910⟩,⟨(R u101 Z1899 101),Z7791,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 (R u120 Z2887 120) 128),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4028 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),(R (R Z7075 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1995 101),Z7835,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4750 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z7318,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2335,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z648,Z5320,Z648,Z648⟩,⟨Z1524,(R (R Z7495 u21 21) u85 85),Z1524,Z1524⟩,Z2547,Z3512⟩,⟨⟨Z770,Z6874,Z770,Z770⟩,⟨Z1754,(R (R Z7628 u21 21) u85 85),Z1754,Z1754⟩,(R u120 Z2690 120),Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1006 24),(R (R Z7101 u21 21) u85 85),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4793 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7360,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2379 u102 102),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u10 Z682 10),(R (R Z6735 u21 21) u85 85),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1549,Z7536,Z1549,Z1549⟩,Z2579,Z3591⟩,⟨⟨(R Z799 u8 8),Z6935,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1815,Z7728,Z1815,Z1815⟩,Z2753,Z3818⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4364,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),(R (R Z7145 u44 44) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2164 u108 108),(R u57 Z3123 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4821 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z7407,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2432,Z3375⟩,⟨⟨Z711,(R (R Z6793 u21 21) u85 85),Z711,Z711⟩,⟨(R u91 Z1590 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2600,Z3641⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6969 u21 21) u85 85),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1869 u108 108),Z7766,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2827 u56 56),Z3863⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4648,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z7167,Z1148,Z1148⟩,(R u37 Z2278 37),(R Z3181 u64 64)⟩,⟨⟨Z582,(R (R Z4884 u8 8) u72 72),Z582,Z582⟩,⟨(R (R Z1495 u85 85) u89 89),Z7462,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u128 Z2471 128),Z3437⟩,⟨⟨Z739,Z6835,Z739,Z739⟩,⟨(R u128 Z1648 128),(R (R Z7608 u21 21) u85 85),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2649,Z3716⟩,⟨⟨Z920,Z7014,Z920,Z920⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7801 u44 44) u108 108),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u128 (R u120 Z2896 120) 128),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23005 ok23005)
