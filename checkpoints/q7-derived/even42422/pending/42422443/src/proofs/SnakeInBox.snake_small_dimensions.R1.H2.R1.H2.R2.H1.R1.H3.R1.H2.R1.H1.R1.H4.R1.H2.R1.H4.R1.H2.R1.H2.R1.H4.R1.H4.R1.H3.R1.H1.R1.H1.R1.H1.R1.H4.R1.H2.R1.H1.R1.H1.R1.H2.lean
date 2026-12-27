import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s28332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 1135009372222488634) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906611405) (lf 891789697402585100) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363565) (lf 122060555403356) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122891) (lf 136352529449000) (lf 122891) (lf 122891)) (node (lf 1071961176664227982) (lf 806234503587856410) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 7305631310497920057364) (lf 16846119067) (lf 16846119067)) (lf 17114816747)) (node (node (lf 2080563219) (lf 1135032459752079460) (lf 2080563219) (lf 2080563219)) (node (lf 9150449853405299277976) (lf 108863664291910) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132901) (lf 127553684439066) (lf 130307766132901) (lf 130307766132901)) (lf 8657969217)) (node (node (lf 52228882915351) (lf 131952938975260) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222010417) (lf 1044909887320621064) (lf 35738222010417) (lf 35738222010417)) (node (lf 139104396091627) (lf 1071946878650286116) (lf 139104396091627) (lf 139104396091627)) (lf 3309867))) (node (node (node (lf 1138823) (lf 86871619690526) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 1135043458425126976) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 7305604285601620901902) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 1071965570347958342) (lf 2023651) (lf 2023651))) (node (node (lf 9961593097067773902854) (lf 131952939196528) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466515) (lf 98417297195044) (lf 1466515) (lf 1466515)) (node (lf 69825364451359) (lf 8560136008302017871892) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768189)) (node (node (lf 101715631349897) (lf 86871619387420) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 140749501890640) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407277777063) (lf 90170691190816) (lf 131407277777063) (lf 131407277777063)) (lf 1157563659344281792)) (node (node (lf 122606218043535) (lf 136352327270428) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151776) (lf 666609716033650700) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9298226494919463764140) (lf 122052099571754) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 107212987154460) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 135798813491208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8043744303020015894674) (lf 990869989521489934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 1071986461069115472) (lf 16712114389) (lf 16712114389))) (node (node (lf 10738565256) (lf 1144021519413788718) (lf 10738565256) (lf 10738565256)) (node (lf 9002857885867424759956) (lf 108863664209968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778321) (lf 720660605996105754) (lf 778321) (lf 778321)) (lf 9445872513900345000124)) (node (node (lf 837756402512576650) (lf 1026913084218572840) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021037) (lf 6051225685288554807304) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227497) (lf 120957017227296) (lf 62129454227497) (lf 62129454227497)) (lf 3326221)) (node (node (lf 105563922088088) (lf 116559776645160) (lf 105563922088088) (lf 105563922088088)) (node (lf 663623) (lf 9445426597056309575692) (lf 663623) (lf 663623)) (node (lf 140203907735759) (lf 17180917808) (lf 140203907735759) (lf 140203907735759)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 139651063988252) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 806234502782550030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 990869989521752078) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956283577)) (node (node (lf 1243022085866012676) (lf 136352327884864) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2023575) (lf 2023504) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 990876586591207450) (lf 6913040483) (lf 6913040483)) (lf 140203773386943)) (node (node (lf 33537319477269) (lf 1135033560136122470) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341883) (lf 9127198728) (lf 8523341883) (lf 8523341883)) (node (lf 1117020816129425576) (lf 8560280130087163756576) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375389)) (node (node (lf 99517413499043) (lf 9298023796645367906344) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519692063621130) (lf 846753699786522636) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 70926084202601) (lf 140750105870396) (lf 70926084202601) (lf 70926084202601)) (lf 3424615)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 138552693588092) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 1062926485121794060) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 127558247841886) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171595) (lf 1144021519011135528) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 891811142845382682) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369885) (lf 738671708118220820) (lf 8389369885) (lf 8389369885)) (lf 16846119099)) (node (node (lf 10671546515) (lf 136354878480486) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 122052099571763) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1062977070778040484) (lf 891797393983979546) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358969585)) (node (node (lf 88521357615255) (lf 864786790262095900) (lf 88521357615255) (lf 88521357615255)) (node (lf 70922862469153) (lf 8707854069482969071624) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057823917) (lf 12616957994) (lf 132507057823917) (lf 132507057823917)) (lf 3178801))) (node (node (node (lf 1204363) (lf 107214061895726) (lf 1204363) (lf 1204363)) (node (lf 89464347790445215167578120) (lf 1144050660901109872) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 16040714383) (lf 8707556835206096961550) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 9445795924111591833670) (lf 2056403) (lf 2056403))) (node (node (lf 10671480967) (lf 139651064365182) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1071955128611618852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699579599) (lf 127553281785876) (lf 140202699579599) (lf 140202699579599)) (lf 141304224719085)) (node (node (lf 828746454143238280) (lf 98966247473180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 1071978769118249054) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394310) (lf 87966299275296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 1135032458745249820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 5903651734897633214476) (lf 581699) (lf 581699)) (node (lf 62129856897071) (lf 140746078945322) (lf 62129856897071) (lf 62129856897071)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 98965375057948) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 806225706555179020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960574963860) (lf 108861181181966) (lf 120960574963860) (lf 120960574963860)) (lf 16980549813)) (node (node (lf 1812127763) (lf 1080971125033140276) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 130853897093168) (lf 1564857) (lf 1564857)) (node (lf 6376005665) (lf 720660608143589402) (lf 6376005665) (lf 6376005665)) (lf 2089087)) (node (node (lf 8043618172539877081226) (lf 131952939303024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971885) (lf 7305604282303086018568) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835916005) (lf 130852622024736) (lf 136904835916005) (lf 136904835916005)) (lf 3260687)) (node (node (lf 11208532131) (lf 9297942731852075089960) (lf 11208532131) (lf 11208532131)) (node (lf 581641) (lf 87970325725196) (lf 581641) (lf 581641)) (node (lf 140203773452463) (lf 122052099571760) (lf 140203773452463) (lf 140203773452463)) (lf 3260747))) (node (node (node (lf 10134610055) (lf 117658348511262) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 16577052686) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241869851) (lf 1071934784022380558) (lf 6241869851) (lf 6241869851)) (lf 9445854497302812360888)) (node (node (lf 117108257235091) (lf 14363033795) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639465) (lf 14898937907) (lf 3825639465) (lf 3825639465)) (node (lf 8634112179769926238370) (lf 891797393312710682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881518900173848766)) (node (node (lf 51131384602653) (lf 1134993975837704220) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575599) (lf 846751502105542664) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 90165322530852) (lf 7449976939) (lf 7449976939)) (lf 3178785)) (node (node (lf 95119098552453) (lf 1135043456814514216) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925325) (lf 103363488743436) (lf 1925325) (lf 1925325)) (node (lf 62129856716849) (lf 120959567364166) (lf 62129856716849) (lf 62129856716849)) (lf 3244397)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 139654621134974) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 8560280119092047478796) (lf 5436465167) (lf 5436465167)) (node (lf 1007715) (lf 129757942218856) (lf 1007715) (lf 1007715))) (node (node (lf 147335430619140) (lf 102266125246522) (lf 147335430619140) (lf 147335430619140)) (node (lf 1369155863667154990) (lf 12013797408) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1135028616763703500) (lf 81369229508628) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 70926889492573)) (node (node (lf 14429642887) (lf 136355549569136) (lf 14429642887) (lf 14429642887)) (node (lf 138001528610971) (lf 127555362160720) (lf 138001528610971) (lf 138001528610971)) (node (lf 1892455) (lf 1044919782925271066) (lf 1892455) (lf 1892455)) (lf 141304224751809)) (node (node (lf 88521357582479) (lf 837768490630152220) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744829) (lf 7305550241306580729868) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127590605) (lf 14898937898) (lf 139104127590605) (lf 139104127590605)) (lf 3309873))) (node (node (node (lf 1597587) (lf 14362894488) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 98415417835528) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 90169483231246) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 1071977664975962192) (lf 1728691) (lf 1728691))) (node (node (lf 9597722761) (lf 116561320198190) (lf 9597722761) (lf 9597722761)) (node (lf 101716973625493) (lf 108863664209962) (lf 101716973625493) (lf 101716973625493)) (node (lf 1004422578034032798) (lf 990873288056635412) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 141304224653501)) (node (node (lf 32437539397651) (lf 16644243484) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570810909) (lf 8707493781512778776584) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 990879885126139936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227913)) (node (node (lf 1318945) (lf 139654620758044) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 84671790792716) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567834670) (lf 990895278289027120) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3178813))) (node (node (node (lf 1105927) (lf 14362894364) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 12013633548) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283796) (lf 127552879132686) (lf 134155184283796) (lf 134155184283796)) (lf 9298276040562678857908)) (node (node (lf 10403111059) (lf 1026922978950807610) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 990895284127760444) (lf 1564851) (lf 1564851)) (node (lf 761889) (lf 8781370839695903424538) (lf 761889) (lf 761889)) (lf 115457138711701987074490430)) (node (node (lf 51129505521691) (lf 117659825012788) (lf 51129505521691) (lf 51129505521691)) (node (lf 1135012671898730668) (lf 720650712538939400) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 136904835915945) (lf 8707755003485306273824) (lf 136904835915945) (lf 136904835915945)) (lf 3195157)) (node (node (lf 1351717) (lf 1116991674909098024) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 8707583855704349605900) (lf 7047094281) (lf 7047094281)) (node (lf 8855513644349823500462) (lf 1071977664975962160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 1044933529370951694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967087323) (lf 8781650056275731136526) (lf 14967087323) (lf 14967087323)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 138552693317756) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 15570231400) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304280612) (lf 8117414153830718210074) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8658083965)) (node (node (lf 51131384569869) (lf 864783491727163420) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 122054918258696) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 108862657576996) (lf 15906726115) (lf 15906726115)) (lf 3227941)) (node (node (lf 99517413499013) (lf 864786797510000686) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925327) (lf 108861046964236) (lf 1925327) (lf 1925327)) (node (lf 70926084186193) (lf 130855172161606) (lf 70926084186193) (lf 70926084186193)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 10201686044) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1117024660661076014) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 7305577264003856629774) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 140753327095916) (lf 2007267) (lf 2007267))) (node (node (lf 13758734477) (lf 14228676780) (lf 13758734477) (lf 13758734477)) (node (lf 483379) (lf 846775147242684452) (lf 483379) (lf 483379)) (node (lf 1135028616763703500) (lf 990873288056373268) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 114852675792889672658419772)) (node (node (lf 88520954929289) (lf 138555109695612) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126003273486450842) (lf 135805524607056) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108203214782563847118569510) (lf 8191345245313766752282) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9482770506747171700928)) (node (node (lf 122608365609119) (lf 864793387331960860) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728417) (lf 666609713886167052) (lf 141300197728417) (lf 141300197728417)) (node (lf 9298240007368016167116) (lf 108857020432426) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424565))) (node (node (node (lf 872488965) (lf 16644595864) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 12013600776) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 78070694625294) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 1071978764487606352) (lf 8389566517) (lf 8389566517))) (node (node (lf 87970460827784) (lf 1080959577409585198) (lf 87970460827784) (lf 87970460827784)) (node (lf 134702859460757) (lf 127555362160682) (lf 134702859460757) (lf 134702859460757)) (node (lf 9371950412022486253726) (lf 1153002877057892372) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139104664395965)) (node (node (lf 85232590957989897477251082) (lf 116558836989982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187757) (lf 8117206978352254140424) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273498665) (lf 8707709967489032486944) (lf 57731273498665) (lf 57731273498665)) (lf 3195149)) (node (node (lf 10805829785) (lf 1116991674238009374) (lf 10805829785) (lf 10805829785)) (node (lf 963883583311200390) (lf 8191048000041778364428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192090855) (lf 14898937904) (lf 132507192090855) (lf 132507192090855)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 16644595740) (lf 4764803079) (lf 4764803079)) (node (lf 103365704188044) (lf 98415686582284) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 891790796914212878) (lf 122609976533143) (lf 122609976533143)) (lf 2089207)) (node (node (lf 1220629) (lf 1026926277485690944) (lf 1220629) (lf 1220629)) (node (lf 1564823) (lf 16577511494) (lf 1564823) (lf 1564823)) (node (lf 1056849) (lf 846761396367867930) (lf 1056849) (lf 1056849)) (lf 141304358887615)) (node (node (lf 33537051025421) (lf 16644751512) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 9127149576) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803241) (lf 1062937480238071840) (lf 136905372803241) (lf 136905372803241)) (lf 3195163)) (node (node (lf 10773348927598900822020) (lf 1116994973444030504) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 647179) (lf 846753699786473484) (lf 647179) (lf 647179)) (node (lf 1974385) (lf 122058407919676) (lf 1974385) (lf 1974385)) (lf 3457381))) (node (node (node (lf 11342520455) (lf 1026927928699289640) (lf 11342520455) (lf 11342520455)) (node (lf 104465350049934) (lf 98416223191060) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967070931) (lf 8117261028144852451348) (lf 14967070931) (lf 14967070931)) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 139652339163262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 15973376110) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132963) (lf 108861986488346) (lf 130307766132963) (lf 130307766132963)) (lf 8658083905)) (node (node (lf 1302559) (lf 98967589650460) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 140746616209416) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3457321)) (node (node (lf 8412526040113757855906) (lf 864790096044884020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 127552744914956) (lf 1925339) (lf 1925339)) (node (lf 70926084153393) (lf 15570108496) (lf 70926084153393) (lf 70926084153393)) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 1080969475228827712) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 990868890010124300) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363561) (lf 127558113624156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 221195) (lf 1134999473395925003) (lf 221195) (lf 221195)) (node (lf 35737416622121) (lf 98416625844250) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 720657309608706068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816731)) (node (node (lf 10268893331) (lf 1135032463510175844) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 108859637760070) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 129752707727386) (lf 134705812644005) (lf 134705812644005)) (lf 141304359002361)) (node (node (lf 52228882915343) (lf 16644407324) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221944865) (lf 1062924286098538504) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127639725) (lf 8707854084876131860516) (lf 139104127639725) (lf 139104127639725)) (lf 3326251))) (node (node (node (lf 1204359) (lf 107212988153886) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 1144050657679884352) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165199) (lf 693632413309550606) (lf 13893165199) (lf 13893165199)) (node (lf 2023635) (lf 1153030364848586822) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863866925062) (lf 131954482970736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482805) (lf 135800692539428) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 108861583835156) (lf 140202699612375) (lf 140202699612375)) (lf 139105067180253)) (node (node (lf 6789122479188201341064) (lf 92369177608220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 1044956071842349148) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108608413863) (lf 738678305187987488) (lf 128108608413863) (lf 128108608413863)) (lf 3195139)) (node (node (lf 122608365592719) (lf 1135012667535654940) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231119008) (lf 8117234002149041668108) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9298240007367613317292) (lf 127550328799274) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 11543863324) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1071955126732570632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 103363622961166) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 1153051255569743952) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 878307492533633076) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 12013142064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1056863) (lf 6936696432321592819738) (lf 1056863) (lf 1056863)) (lf 9445872513899808129212)) (node (node (lf 981871590588432522) (lf 136350717378600) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557138605) (lf 693629112224530440) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258153) (lf 122056528871456) (lf 7047258153) (lf 7047258153)) (lf 3162383)) (node (node (lf 1335331) (lf 6641611585233067819048) (lf 1335331) (lf 1335331)) (node (lf 7047094343) (lf 720652909012058124) (lf 7047094343) (lf 7047094343)) (node (lf 140203907735727) (lf 108857020432432) (lf 140203907735727) (lf 140203907735727)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 94568604327966) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 98415820488718) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 999877188910710798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238713)) (node (node (lf 10182836931262867980292) (lf 136352529645632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361316282518) (lf 14764703795) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 999883785980166170) (lf 15504023779) (lf 15504023779)) (lf 9445881521099734106334)) (node (node (lf 51129505521685) (lf 94568603435036) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341871) (lf 74772159791112) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664621465768) (lf 8781650066171335786528) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490077)) (node (node (lf 125905692565667) (lf 9371810772940340330536) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695949) (lf 9395634188) (lf 1695949) (lf 1695949)) (node (lf 62129856913457) (lf 8707755018878469062716) (lf 62129856913457) (lf 62129856913457)) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 139652339433598) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 1071933684510752780) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541480) (lf 129757271130206) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1269899) (lf 95669055479854) (lf 1269899) (lf 1269899)) (node (lf 1369129474381430824) (lf 98416626106394) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1567320846287716380) (lf 81367082024980) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 9372081034554964132026)) (node (node (lf 14429642899) (lf 1135033563021803622) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 122057803939920) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099005867797004452) (lf 8707755000186771390490) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358969537)) (node (node (lf 88521357615247) (lf 116559909863452) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268288241696) (lf 8707908112678497615880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091597) (lf 13288128554) (lf 139104396091597) (lf 139104396091597)) (lf 3211569))) (node (node (node (lf 1335435) (lf 107215269855296) (lf 1335435) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 1144052860461236348) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1071978770998018190) (lf 87970459942926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056371) (lf 999920069864292432) (lf 2056371) (lf 2056371))) (node (node (lf 11745353871) (lf 878300895061114926) (lf 11745353871) (lf 11745353871)) (node (lf 93091568007182266614972436) (lf 12012879914) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202699579551) (lf 129752305074196) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719069)) (node (node (lf 828750302635278472) (lf 102264782405660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977629) (lf 1153049059969204328) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266394278) (lf 1071944679626719264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 1144040757645852700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 693631311247785996) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 1071978764487606314) (lf 69826572574767) (lf 69826572574767)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 105562444922908) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 806234502648332300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098999269653364884) (lf 9530114062) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547861)) (node (node (lf 10134659219) (lf 136352529547316) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 12617932860) (lf 1515687) (lf 1515687)) (node (lf 8657821729) (lf 8117288053041151606810) (lf 8657821729) (lf 8657821729)) (lf 70927023726687)) (node (node (lf 18143888236565) (lf 16644407448) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787683500) (lf 693629114774667272) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 128108608659625) (lf 140748226822176) (lf 128108608659625) (lf 128108608659625)) (lf 3293455)) (node (node (lf 15235063971) (lf 9371729708147047514152) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 7305631306099873546252) (lf 7047012361) (lf 7047012361)) (node (lf 140203773255855) (lf 127550328799280) (lf 140203773255855) (lf 140203773255855)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 1026907585788018718) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 891811142040076302) (lf 61026184060971) (lf 61026184060971)) (node (lf 6376087635) (lf 1152999578523009038) (lf 6376087635) (lf 6376087635)) (lf 1153058410315284664)) (node (node (lf 117110136283283) (lf 125358553784420) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 14899634270) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 84667764441114) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054)) (node (node (lf 33537050976269) (lf 94569274605596) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 108860778528776) (lf 12953575583) (lf 12953575583)) (node (lf 7315742763) (lf 11006246948) (lf 7315742763) (lf 7315742763)) (lf 3211553)) (node (node (lf 125905692598437) (lf 1144050656069271592) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679499) (lf 8117414146134136815628) (lf 1679499) (lf 1679499)) (node (lf 70926084186217) (lf 122059079008326) (lf 70926084186217) (lf 70926084186217)) (lf 3260781)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 7084360467899201519662) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 8781641047976964751372) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 130857453863016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 147336437276682) (lf 105564660129856) (lf 147336437276682) (lf 147336437276682)) (node (lf 1369155863667154984) (lf 98417028759584) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510666338508) (lf 9932505108) (lf 121510666338508) (lf 121510666338508)) (lf 70926889492541)) (node (node (lf 7895918115861830975622) (lf 1135039060579942512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 129749620490291) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616135) (lf 1062934181703188506) (lf 61029942616135) (lf 61029942616135)) (lf 141304224686273)) (node (node (lf 122606352326807) (lf 864790088797028380) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 639588118269378572) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127590573) (lf 15570108458) (lf 139104127590573) (lf 139104127590573)) (lf 3326257))) (node (node (node (lf 1597603) (lf 125354527252580) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 98415417884680) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 738668409583337486) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1153042459476590672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805698701) (lf 1026916381881040942) (lf 10805698701) (lf 10805698701)) (node (lf 134702591025317) (lf 12013142058) (lf 134702591025317) (lf 134702591025317)) (node (lf 1144036915530088606) (lf 999880487445594132) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224522429)) (node (node (lf 50031738724379) (lf 139648178307100) (lf 50031738724379) (lf 50031738724379)) (node (lf 11658900736126696767516) (lf 5682236760618164142088) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1908841) (lf 103364830920736) (lf 1908841) (lf 1908841)) (lf 3260681)) (node (node (lf 2214846493) (lf 6862945487022662680606) (lf 2214846493) (lf 2214846493)) (node (lf 12027736546106338197510) (lf 7305604284502109274124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 13288128560) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277117))) (node (node (node (lf 1006706695) (lf 125353654517788) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 9396215820) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631495) (lf 129751902421006) (lf 122609976631495) (lf 122609976631495)) (lf 1040503)) (node (node (lf 14161207443) (lf 1080971125435793466) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 1112510066856788028) (lf 1466535) (lf 1466535)) (node (lf 8657805393) (lf 90170288537626) (lf 8657805393) (lf 8657805393)) (lf 141304358985967)) (node (node (lf 15944730714125) (lf 116560716038202) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913260) (lf 90169080578056) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136905372803301) (lf 990879885126402080) (lf 136905372803301) (lf 136905372803301)) (lf 3227925)) (node (node (lf 55528894308389) (lf 9297969753449839362088) (lf 55528894308389) (lf 55528894308389)) (node (lf 860169) (lf 8781370831999322030092) (lf 860169) (lf 860169)) (node (lf 9372026984762365821102) (lf 108864268189756) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3514795))) (node (node (node (lf 1122313) (lf 878307491728326696) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 1071955127135223822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832853203) (lf 6936669407425293664276) (lf 14832853203) (lf 14832853203)) (lf 8389615675)) (node (node (lf 810731505810817156) (lf 138552693776508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 16577790056) (lf 16711622837) (lf 16711622837)) (node (lf 13134568226422340206628) (lf 8560136011600552755226) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 70927023841345)) (node (node (lf 85835946946058649289785356) (lf 136350716461084) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325179) (lf 127552476479496) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 11006509092) (lf 16846266603) (lf 16846266603)) (lf 3260709)) (node (node (lf 125906229502117) (lf 116559910895662) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695883) (lf 9395896332) (lf 1695883) (lf 1695883)) (node (lf 70926084186161) (lf 140750776959046) (lf 70926084186161) (lf 70926084186161)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 13087473692) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1135043457619820596) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989263) (lf 666610815545278478) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 140753461313646) (lf 2007251) (lf 2007251))) (node (node (lf 918828891447050372) (lf 125355869429860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482931) (lf 12013830180) (lf 1482931) (lf 1482931)) (node (lf 138553297895628) (lf 1071938082557001748) (lf 138553297895628) (lf 138553297895628)) (lf 114852675792889672658288700)) (node (node (lf 88520954912905) (lf 139654620864638) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 130849266335795) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777123) (lf 8560280126788628873242) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124410560)) (node (node (lf 87421577519247) (lf 136351924568092) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197695649) (lf 6936642381429482881036) (lf 141300197695649) (lf 141300197695649)) (node (lf 9298240007368016167084) (lf 990900775847247914) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473717))) (node (node (node (lf 1409359877) (lf 138548666785916) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 16577003528) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698602707) (lf 999877188910399502) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 1153043558988234832) (lf 7852564533) (lf 7852564533))) (node (node (lf 9530605704) (lf 1080971124630487086) (lf 9530605704) (lf 9530605704)) (node (lf 134702322458773) (lf 130853897093162) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 8560280123490093989908) (lf 778333) (lf 778333)) (lf 139104127525053)) (node (node (lf 85232590957988797898440714) (lf 1035914785915191326) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472891) (lf 666607514460258312) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454243881) (lf 8781496943784004911136) (lf 62129454243881) (lf 62129454243881)) (lf 3244301)) (node (node (lf 106113677910169) (lf 8855301933377975222302) (lf 106113677910169) (lf 106113677910169)) (node (lf 1035941177349128326) (lf 8559982881516640485388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 15570108464) (lf 140203907735787) (lf 140203907735787)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 138547794247708) (lf 1543626759) (lf 1543626759)) (node (lf 129754989961380) (lf 76973800554508) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951430) (lf 8117459183229922230286) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023655)) (node (node (lf 10182836931262867980292) (lf 1026927930309902400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2023615) (lf 655411) (lf 2023615) (lf 2023615)) (node (lf 663585) (lf 10335109146) (lf 663585) (lf 663585)) (lf 141304358756543)) (node (node (lf 51129237069837) (lf 138552827641980) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523358271) (lf 74772159741960) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664621465828) (lf 1071944679627030560) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244315)) (node (node (lf 95119098552483) (lf 9297996775047603634216) (lf 95119098552483) (lf 95119098552483)) (node (lf 745539) (lf 9395585036) (lf 745539) (lf 745539)) (node (lf 70926084202605) (lf 127555966140476) (lf 70926084202605) (lf 70926084202605)) (lf 3539301))) (node (node (node (lf 11342651529) (lf 1080971124227833896) (lf 11342651529) (lf 11342651529)) (node (lf 130854635823270) (lf 846775146168942612) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846151899) (lf 9445426601454356086804) (lf 16846151899) (lf 16846151899)) (lf 16980599019)) (node (node (lf 954862087049461892) (lf 1080989264223535204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416524441) (lf 16577839214) (lf 12416524441) (lf 12416524441)) (node (lf 128108474425509) (lf 10335420442) (lf 128108474425509) (lf 128108474425509)) (lf 8658067569)) (node (node (lf 18144022454287) (lf 102266124582940) (lf 18144022454287) (lf 18144022454287)) (node (lf 9371810785588751483038) (lf 8117459179931387346952) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68727060930661) (lf 130852890460196) (lf 68727060930661) (lf 68727060930661)) (lf 3162411)) (node (node (lf 8412490009117514285188) (lf 1135006073687605300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794187) (lf 129751768203276) (lf 1794187) (lf 1794187)) (node (lf 62129454063665) (lf 15838576720) (lf 62129454063665) (lf 62129454063665)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 136352328155200) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 999876089399083020) (lf 15906480269) (lf 15906480269)) (node (lf 141303419347177) (lf 129757136912476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 352267) (lf 1134999473396146216) (lf 352267) (lf 352267)) (node (lf 62125695688745) (lf 846775146571595802) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 8117288049742616723476) (lf 1810525) (lf 1810525)) (lf 17114816699)) (node (node (lf 10671562903) (lf 1144039659006836836) (lf 10671562903) (lf 10671562903)) (node (lf 33539064422427) (lf 990900781685899334) (lf 33539064422427) (lf 33539064422427)) (node (lf 134706081079461) (lf 130852219371546) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002353)) (node (node (lf 86441664369572614550798358) (lf 138550008840220) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 70922862567473) (lf 1071931485487497224) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 393258) (lf 139104396091621) (lf 139104396091621)) (lf 3440943))) (node (node (node (lf 1335431) (lf 107213659242536) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 1117024664284954724) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 8117261024846317568014) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 8707863110767084290118) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105864873598986) (lf 16644595884) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538661720085) (lf 990890335318802468) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245099679) (lf 9932767252) (lf 122610245099679) (lf 122610245099679)) (lf 139105067180221)) (node (node (lf 720660063086346376) (lf 11543969820) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504349) (lf 1071977669606621276) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407143526599) (lf 846764694902751264) (lf 131407143526599) (lf 131407143526599)) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 16644735004) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027620096901280) (lf 8559955859918876213260) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1957999) (lf 129749620490282) (lf 1957999) (lf 1957999)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 13087637532) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1153019920025387016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134705007206549) (lf 7305757407988951777294) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 1153052355081388112) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 116561320247348) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123072213014) (lf 120958292295728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 778273) (lf 87971265249306) (lf 778273) (lf 778273)) (lf 9335178535360133824700)) (node (node (lf 981886983952621706) (lf 102266125353018) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139101174472885) (lf 693629112627183624) (lf 139101174472885) (lf 139101174472885)) (node (lf 7584161833) (lf 127554087092256) (lf 7584161833) (lf 7584161833)) (lf 3211535)) (node (node (lf 2885984291) (lf 6862972514117985091624) (lf 2885984291) (lf 2885984291)) (node (lf 5436399625) (lf 720652909414711308) (lf 5436399625) (lf 5436399625)) (node (lf 131407411994799) (lf 990900775847247920) (lf 131407411994799) (lf 131407411994799)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 783713205909569566) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 98415820537870) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 1044913185855504398) (lf 1794139) (lf 1794139)) (lf 141303956185273)) (node (node (lf 1243022086335799300) (lf 1135014321366990912) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1515577) (lf 14765416540) (lf 1515577) (lf 1515577)) (node (lf 15369789603) (lf 846761396367917082) (lf 15369789603) (lf 15369789603)) (lf 9445881521099734106302)) (node (node (lf 33537319477261) (lf 783713199668314140) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341855) (lf 990866690986606600) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664621449384) (lf 9445777888822361391136) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3440927)) (node (node (lf 125906229436579) (lf 1117018063188557864) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679555) (lf 76971183046668) (lf 1679555) (lf 1679555)) (node (lf 70926084202577) (lf 8560280145480326545468) (lf 70926084202577) (lf 70926084202577)) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 136355549380720) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 1152998479011381260) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525096) (lf 130856782774366) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1155085) (lf 107214062059566) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 806234503990509600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 139103053766869) (lf 9932455956) (lf 139103053766869) (lf 139103053766869)) (lf 2072701)) (node (node (lf 10671546503) (lf 1144040762276560998) (lf 10671546503) (lf 10671546503)) (node (lf 138001528627387) (lf 122053777408080) (lf 138001528627387) (lf 138001528627387)) (node (lf 1099008066820260004) (lf 990876586591518746) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358904001)) (node (node (lf 105014166282395) (lf 1080959575597105180) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268019740704) (lf 8781713103371979554824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104396091565) (lf 655402) (lf 139104396091565) (lf 139104396091565)) (lf 3244337))) (node (node (node (lf 1597579) (lf 14228676760) (lf 1597579) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 806222407751811080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 663631) (lf 720654011073822734) (lf 663631) (lf 663631)) (node (lf 1859795) (lf 1044956066809086032) (lf 1859795) (lf 1859795))) (node (node (lf 13892837519) (lf 878304193596047406) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447589) (lf 1466410) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699514015) (lf 891794095449096212) (lf 140202699514015) (lf 140202699514015)) (lf 141304224719037)) (node (node (lf 828750302635262088) (lf 14362542108) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723839311925) (lf 76974940848136) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076843046387410583718) (lf 10737811488) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 136355548889116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 693631311650439180) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 1153049056546455594) (lf 69826438291503) (lf 69826438291503)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 107215269134364) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380318601226) (lf 98415686320140) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 134154714497172) (lf 120955809267726) (lf 134154714497172) (lf 134154714497172)) (lf 16443547829)) (node (node (lf 10403094675) (lf 1135014320561684532) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 16577429564) (lf 1515671) (lf 1515671)) (node (lf 761937) (lf 8560009910810986151962) (lf 761937) (lf 761937)) (lf 115457138711704186634747966)) (node (node (lf 18143888236557) (lf 1080959578282000430) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 8707556831907562078216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136905372803303) (lf 891800692518862880) (lf 136905372803303) (lf 136905372803303)) (lf 3326223)) (node (node (lf 15235080355) (lf 6862999535715749363752) (lf 15235080355) (lf 15235080355)) (node (lf 860241) (lf 720652911562194956) (lf 860241) (lf 860241)) (node (lf 9372026984762366017742) (lf 999920069864292400) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 94569275416616) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 98415820800014) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255168603) (lf 8191345238716696985614) (lf 8255168603) (lf 8255168603)) (lf 1121531563521933496)) (node (node (lf 99516071190661) (lf 131955624009840) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 15570108467) (lf 12953526453) (lf 12953526453)) (node (lf 59930430971941) (lf 990876586591256602) (lf 59930430971941) (lf 59930430971941)) (lf 2105473)) (node (node (lf 51129237020685) (lf 810740295393411100) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 9127460872) (lf 17114341567) (lf 17114341567)) (node (lf 7449960491) (lf 90165322580004) (lf 7449960491) (lf 7449960491)) (lf 3277089)) (node (node (lf 125906229469349) (lf 810743601981456430) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695939) (lf 8560136003903971360780) (lf 1695939) (lf 1695939)) (node (lf 62129722695761) (lf 127556637229126) (lf 62129722695761) (lf 62129722695761)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 7084387489496965791790) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 9445723834631716569100) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 140753058660456) (lf 2023669) (lf 2023669))) (node (node (lf 1206980094170578948) (lf 107215270019136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 135800424103968) (lf 1466419) (lf 1466419)) (node (lf 138553297944788) (lf 891794094777827348) (lf 138553297944788) (lf 138553297944788)) (lf 70926889361469)) (node (node (lf 88520954929301) (lf 1144046259834699888) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004373065261234) (lf 129754385449040) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108203214782563847118798886) (lf 1071941381092147226) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141303956250817)) (node (node (lf 105014166282383) (lf 136351521865756) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557171361) (lf 5682263784414951669772) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497500845) (lf 15972810794) (lf 130307497500845) (lf 130307497500845)) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 125357413040228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 846775145363636232) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 9529802766) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1044957166320730192) (lf 2007157) (lf 2007157))) (node (node (lf 10805698697) (lf 1026927929101942830) (lf 10805698697) (lf 10805698697)) (node (lf 103915996881045) (lf 120958292295722) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144036915530023070) (lf 1062930883168305172) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 139104664527069)) (node (node (lf 85231410240267290920763402) (lf 756691609017712670) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658900736126696718364) (lf 78074452492296) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 62129454243941) (lf 8117414157129253093408) (lf 62129454243941) (lf 62129454243941)) (lf 3293449)) (node (node (lf 4362346527) (lf 783720903766032414) (lf 4362346527) (lf 4362346527)) (node (lf 127008023044231) (lf 693631313797922828) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567638062) (lf 655408) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3309885))) (node (node (node (lf 1543577607) (lf 131954482479132) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 16577036300) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 130851414065166) (lf 122609976631447) (lf 122609976631447)) (lf 974951)) (node (node (lf 14161240211) (lf 116561320345664) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 1071960077420576828) (lf 1466519) (lf 1466519)) (node (lf 6241787937) (lf 7305649328194964455450) (lf 6241787937) (lf 6241787937)) (lf 141304358985951)) (node (node (lf 33537051025429) (lf 136351925338170) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898681516) (lf 738665111048454152) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 132506789388457) (lf 999887084515360800) (lf 132506789388457) (lf 132506789388457)) (lf 3277077)) (node (node (lf 10773132748219717271556) (lf 9371756729744811786280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 745551) (lf 90169349013516) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 12617121852) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3375461))) (node (node (node (lf 1188972292462395396) (lf 116561320149032) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131403384938639) (lf 806229005626982420) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 84672327663636) (lf 16846135515) (lf 16846135515)) (lf 8523833435)) (node (node (lf 954846693886673028) (lf 139652205404286) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526441) (lf 15839158380) (lf 12953526441) (lf 12953526441)) (node (lf 13134604255219359170596) (lf 8707709964190497603610) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 8658083953)) (node (node (lf 85837127663781805736280084) (lf 1134999473395925020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 129751499767816) (lf 12819226783) (lf 12819226783)) (node (lf 16040943843) (lf 120957285662756) (lf 16040943843) (lf 16040943843)) (lf 3309861)) (node (node (lf 125906229436549) (lf 1080959579624177710) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794243) (lf 120955675049996) (lf 1794243) (lf 1794243)) (node (lf 62129722499121) (lf 14764703824) (lf 62129722499121) (lf 62129722499121)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 86871619387403) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 1117024661466382394) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731087) (lf 8191020979543525720078) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 990900775847329862) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 125357413204068) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 16577232932) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 103364025614356) (lf 1826911) (lf 1826911)) (lf 141304224768237)) (node (node (lf 101715631349909) (lf 139654621323390) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 130853897093200) (lf 1548349) (lf 1548349)) (node (lf 128108608643271) (lf 9445723842328297963546) (lf 128108608643271) (lf 128108608643271)) (lf 1157564759124345024)) (node (node (lf 105014032031887) (lf 1135009369000722460) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118368) (lf 81373255860236) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8855504637150434525356) (lf 999907975236206634) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506485))) (node (node (node (lf 2483101701) (lf 138551552573564) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 891811141637423112) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430134419) (lf 9529851918) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1062977062656868432) (lf 16980582645) (lf 16980582645))) (node (node (lf 10738581644) (lf 136352529498158) (lf 10738581644) (lf 10738581644)) (node (lf 6936804533563976614036) (lf 1466416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376104017) (lf 9445723839029763080212) (lf 6376104017) (lf 6376104017)) (lf 9445872513900345131228)) (node (node (lf 85232590957989897410068490) (lf 136350046289950) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399665325) (lf 666607517010395144) (lf 103916399665325) (lf 103916399665325)) (node (lf 7047274537) (lf 108862389141536) (lf 7047274537) (lf 7047274537)) (lf 3260685)) (node (node (lf 12953329823) (lf 783720904437121064) (lf 12953329823) (lf 12953329823)) (node (lf 1035945575395639430) (lf 8707556834106585333772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735783) (lf 15838576688) (lf 140203907735783) (lf 140203907735783)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 138551552344092) (lf 2617368583) (lf 2617368583)) (node (lf 129753983254668) (lf 990890333708189708) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 8191246159524894654478) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023639)) (node (node (lf 1243008891726479364) (lf 1035935129564659776) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1368215) (lf 1466448) (lf 1368215) (lf 1368215)) (node (lf 1056801) (lf 891797393312661530) (lf 1056801) (lf 1056801)) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 136354743910500) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341807) (lf 990866690986557448) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579048063144) (lf 1153009474127659040) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277083)) (node (node (lf 99517145063587) (lf 9371783751342576058408) (lf 99517145063587) (lf 99517145063587)) (node (lf 876611) (lf 76971182997516) (lf 876611) (lf 876611)) (node (lf 62129856946257) (lf 129754989428796) (lf 62129856946257) (lf 62129856946257)) (lf 3359079))) (node (node (node (lf 756688309476966532) (lf 136350716461067) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130853629116558) (lf 12013699092) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967070875) (lf 6936696429023057936404) (lf 14967070875) (lf 14967070875)) (lf 16980599003)) (node (node (lf 954862087250813060) (lf 136354743804004) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622825) (lf 17181335680) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 120956614574106) (lf 130307497681061) (lf 130307497681061)) (lf 70926889525313)) (node (node (lf 52229017165851) (lf 105564659515420) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 990866690986868744) (lf 1581121) (lf 1581121)) (node (lf 1639371844329750628) (lf 999889283538616356) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195179)) (node (node (lf 8412526037914533249156) (lf 864793394579767354) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925259) (lf 130851279847436) (lf 1925259) (lf 1925259)) (node (lf 70926083956785) (lf 15972810832) (lf 70926083956785) (lf 70926083956785)) (lf 3359091))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 6912598055) (lf 131955623821424) (lf 6912598055) (lf 6912598055)) (node (lf 129757137707148) (lf 1044912086343876620) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507124990184) (lf 130856648556636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155211) (lf 1135014319756378152) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 12013748250) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869853) (lf 90169885884436) (lf 6241869853) (lf 6241869853)) (lf 16846250171)) (node (node (lf 14429659287) (lf 1080990367493259366) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 1044943977214443590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008067021611234) (lf 140747824168986) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002305)) (node (node (lf 86441664369572614550765582) (lf 139649520484380) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 70922862567457) (lf 1152996279988125704) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057823949) (lf 5369102378) (lf 132507057823949) (lf 132507057823949)) (lf 3457327))) (node (node (node (lf 1597575) (lf 13087637656) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 1135043461646352496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972559) (lf 8191048001141289992206) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 8781713137456840015942) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044522893318) (lf 138551552737404) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93091568025198314593337380) (lf 999897534573559844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612319) (lf 120956211920916) (lf 140202699612319) (lf 140202699612319)) (lf 139105067049149)) (node (node (lf 828750302635278484) (lf 95667712540700) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 1153042462899437660) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 10737762336) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 136354743484444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 9445399575458545303564) (lf 1597507) (lf 1597507)) (node (lf 69826572574823) (lf 130849266335786) (lf 69826572574823) (lf 69826572574823)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 107214061027356) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488291) (lf 806222408020246540) (lf 32438747488291) (lf 32438747488291)) (node (lf 134155184283858) (lf 846754800640425998) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 9445732885811436437596) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 1026919680415924276) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 122057803939888) (lf 1515699) (lf 1515699)) (node (lf 8657821777) (lf 7305631313796454940698) (lf 8657821777) (lf 8657821777)) (lf 9445872510601273245884)) (node (node (lf 981886983751221386) (lf 105564660236352) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139101174472877) (lf 84671522357256) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789404901) (lf 129753110380576) (lf 132506789404901) (lf 132506789404901)) (lf 3244303)) (node (node (lf 6644129827) (lf 7084333443002902364200) (lf 6644129827) (lf 6644129827)) (node (lf 860231) (lf 6936696424625011425292) (lf 860231) (lf 860231)) (node (lf 140203773485231) (lf 120952453726256) (lf 140203773485231) (lf 140203773485231)) (lf 3195211))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 12013649934) (lf 34637904994347) (lf 34637904994347)) (node (lf 6376104027) (lf 1062927584633421838) (lf 6376104027) (lf 6376104027)) (lf 1153058410315284712)) (node (node (lf 99516071190675) (lf 1144021520621748288) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 14764925020) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 10335158298) (lf 15504007331) (lf 15504007331)) (lf 9445881521099733975230)) (node (node (lf 51129505521677) (lf 136350045290524) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575611) (lf 103363220307976) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 11006197796) (lf 1925227) (lf 1925227)) (lf 3490079)) (node (node (lf 99517413531813) (lf 1117024660258422824) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 990868890009862156) (lf 1794253) (lf 1794253)) (node (lf 70926084202545) (lf 13288210502) (lf 70926084202545) (lf 70926084202545)) (lf 3195245)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 138555109507196) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 8191345237617185357836) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 140752387571806) (lf 958563) (lf 958563))) (node (node (lf 1206980094170578948) (lf 107214464712756) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369155862660497448) (lf 10737836064) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 139103053717709) (lf 891794094777778196) (lf 139103053717709) (lf 139103053717709)) (lf 70926889558125)) (node (node (lf 14429708439) (lf 136355549110384) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 135804584968272) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008067021611172) (lf 999883785980477466) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224751857)) (node (node (lf 122606352326811) (lf 136351119163420) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691421857) (lf 78074720927756) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057627309) (lf 14764703786) (lf 132507057627309) (lf 132507057627309)) (lf 3260721))) (node (node (node (lf 1335443) (lf 14362542219) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 806225706286743560) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965263) (lf 8781370833098833657870) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 1062970465587003472) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574514024582) (lf 878307492130979886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 2023466) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144036915530088654) (lf 8707754996888236507156) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 126454038577180) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311901) (lf 630578719991365640) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 87966299324448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 138555109113884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1859779) (lf 6936669403027247153164) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567834702) (lf 12616958000) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 14228217884) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 9395658764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098999269653364884) (lf 122055320911886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443416757)) (node (node (lf 14161191059) (lf 878307492936286266) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 891816092325429308) (lf 2023609) (lf 2023609)) (node (lf 1056861) (lf 8707583863400931000346) (lf 1056861) (lf 1056861)) (lf 115457138711704186634616894)) (node (node (lf 33537319477275) (lf 1135002773810544686) (lf 33537319477275) (lf 33537319477275)) (node (lf 1135012671898730676) (lf 87970057289736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 132506789404841) (lf 8117459193125526880288) (lf 132506789404841) (lf 132506789404841)) (lf 3178773)) (node (node (lf 1017911383462019235) (lf 7084360464600666636328) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 663561) (lf 8117288045344570212364) (lf 663561) (lf 663561)) (node (lf 9372026984762366017710) (lf 1062970465587003440) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3277149))) (node (node (node (lf 13355901063) (lf 107213927809064) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 135799216144398) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376087579) (lf 8707854072781503954958) (lf 6376087579) (lf 6376087579)) (lf 1153058410315186360)) (node (node (lf 117108257235077) (lf 16644735171) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622761) (lf 15570722920) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418583777378) (lf 103364428267546) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023841393)) (node (node (lf 51131384569877) (lf 837761893560287260) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 120955406614536) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 103365099356196) (lf 16040960235) (lf 16040960235)) (lf 3195173)) (node (node (lf 125905424130181) (lf 837765199745728558) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794255) (lf 8781496932788888633356) (lf 1794255) (lf 1794255)) (node (lf 62129722695729) (lf 129755660517446) (lf 62129722695729) (lf 62129722695729)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 8412580084404233699374) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 81373390077966) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 130857722298476) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 14228488331) (lf 11610988677) (lf 11610988677)) (node (lf 434227) (lf 98417296932900) (lf 434227) (lf 434227)) (node (lf 138553297944780) (lf 81369229557780) (lf 138553297944780) (lf 138553297944780)) (lf 68726792364093)) (node (node (lf 84122774184073) (lf 138555109236860) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 129750358917200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214755541699262988326) (lf 1153006175592775706) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1157564759124410608)) (node (node (lf 122606352326799) (lf 1135006070465789980) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197728441) (lf 5903624713299868942348) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127393965) (lf 17180917802) (lf 139104127393965) (lf 139104127393965)) (lf 3391797))) (node (node (node (lf 1089541) (lf 131954482806896) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 9127223304) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698586323) (lf 891790796242894862) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 1062971565098647632) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805682313) (lf 1035935128356700206) (lf 10805682313) (lf 10805682313)) (node (lf 134702859460773) (lf 122057803939882) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144036915261587614) (lf 1071938082557263892) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 139104664527037)) (node (node (lf 85232590831888008332066826) (lf 783713206781984798) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187765) (lf 639585919246123016) (lf 106115557187765) (lf 106115557187765)) (node (lf 7047274597) (lf 8560136014899087638560) (lf 7047274597) (lf 7047274597)) (lf 3178765)) (node (node (lf 1297071879269629980) (lf 117659288191006) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1035945575865442498) (lf 8117261023746805940236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110621361578709332299202606) (lf 14764703792) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 16644136988) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 891811141905858572) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 140747018862606) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 117660831973440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564839) (lf 13289021510) (lf 1564839) (lf 1564839)) (node (lf 8657805345) (lf 738675006653104154) (lf 8657805345) (lf 8657805345)) (lf 141304358887647)) (node (node (lf 51129237069845) (lf 16644735128) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592315) (lf 8117306057544056471560) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 1044923081460154400) (lf 136904835899561) (lf 136904835899561)) (lf 3162395)) (node (node (lf 10773348921001831055364) (lf 7084387486198430908456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 876623) (lf 738667310071709708) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 120958896275516) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391845))) (node (node (node (lf 10268778631) (lf 1026913083346157608) (lf 10268778631) (lf 10268778631)) (node (lf 131404458745999) (lf 806234503185203220) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853147) (lf 693635711844433940) (lf 14832853147) (lf 14832853147)) (lf 8523833403)) (node (node (lf 954862087250813074) (lf 16644751555) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 16577822828) (lf 12953526425) (lf 12953526425)) (node (lf 13134604257418583777316) (lf 8781496940485470027802) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 70927023743041)) (node (node (lf 85837127663781805736230924) (lf 95669054717980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 130851011411976) (lf 17114325167) (lf 17114325167)) (node (lf 16846282987) (lf 127554355527716) (lf 16846282987) (lf 16846282987)) (lf 3424553)) (node (node (lf 6641602578041397330052) (lf 837768498280611892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925315) (lf 122055186694156) (lf 1925315) (lf 1925315)) (node (lf 70926084153425) (lf 14898937936) (lf 70926084153425) (lf 70926084153425)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 86871620280350) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1117024661869035584) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 84671925010446) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 1062958370958999622) (lf 2056439) (lf 2056439))) (node (node (lf 9961448981879698046982) (lf 126456924831846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466531) (lf 891811143516471332) (lf 1466531) (lf 1466531)) (node (lf 8523603999) (lf 8117414150532183326740) (lf 8523603999) (lf 8523603999)) (lf 141304224768221)) (node (node (lf 101715094446217) (lf 1144052856904466556) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 130849870561360) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777095) (lf 9445777885523826507802) (lf 131407277777095) (lf 131407277777095)) (lf 1157564758855909568)) (node (node (lf 122606218076303) (lf 1080969471201902620) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231151800) (lf 7305577262904345001996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9298240007368015970476) (lf 120952453726250) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 86870746972188) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468516) (lf 98415418146824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698569875) (lf 78070694674446) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 1153049056546455632) (lf 16712114405) (lf 16712114405))) (node (node (lf 10738581640) (lf 1135014320159031342) (lf 10738581640) (lf 10738581640)) (node (lf 9002857885867424759972) (lf 2023472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376103969) (lf 720660605593452570) (lf 6376103969) (lf 6376103969)) (lf 9445872513900345131196)) (node (node (lf 120409073868947) (lf 1134993977717522462) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021045) (lf 9445399573259522048008) (lf 139100906021045) (lf 139100906021045)) (node (lf 7584161893) (lf 10738073632) (lf 7584161893) (lf 7584161893)) (lf 3293453)) (node (node (lf 12953329817) (lf 837764099965665320) (lf 12953329817) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 8781343810401557757964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192058031) (lf 15972810800) (lf 132507192058031) (lf 132507192058031)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 139647305891868) (lf 4764852231) (lf 4764852231)) (node (lf 129754989961356) (lf 806225706689396750) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 8781541969884674048014) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956283625)) (node (node (lf 1243022086335799314) (lf 1080971125838446656) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 2023591) (lf 974928) (lf 2023591) (lf 2023591)) (node (lf 8657707041) (lf 84667764391962) (lf 8657707041) (lf 8657707041)) (lf 140204578824383)) (node (node (lf 18143888187405) (lf 136354878128230) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 1062924286098227208) (lf 4228341791) (lf 4228341791)) (node (lf 1080992019110461608) (lf 8191345248612301635616) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293467)) (node (node (lf 125905424130211) (lf 1116998271978962984) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 990868890009813004) (lf 876635) (lf 876635)) (node (lf 62129856946225) (lf 130854501072956) (lf 62129856946225) (lf 62129856946225)) (lf 3408231))) (node (node (node (lf 106507) (lf 136350716682280) (lf 106507) (lf 106507)) (node (lf 130854635823246) (lf 1071955127537877012) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698569883) (lf 87970862596116) (lf 14698569883) (lf 14698569883)) (lf 16980598971)) (node (node (lf 1237015) (lf 136354744262756) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 108857020432435) (lf 16711622809) (lf 16711622809)) (node (lf 134706081112293) (lf 122056126218266) (lf 134706081112293) (lf 134706081112293)) (lf 8658067521)) (node (node (lf 52229017165839) (lf 14228488220) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356260913) (lf 999873890375827464) (lf 35738356260913) (lf 35738356260913)) (node (lf 1639378441600868458) (lf 1062939679261327396) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244331)) (node (node (lf 8412526040113556504708) (lf 1080966176693944378) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478226382986) (lf 140746884644876) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192107241) (lf 17180917840) (lf 132507192107241) (lf 132507192107241)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ec1ff46e782161172335c65906e63b32228c6590dcd0c4e1a0867f0d7d0afe14e833d05820afc189804f03c2033401a42af853a326205cc087003200a40448be11732114415780f3023a047c05c445188a22e6478c883b1e220fec1f580870112125c67281c1023602ea228cb991e322f8441d8f11010e31046728dcd1d660ae441782db08a23b043358dc09d83114441783791d8111465f08b991076021c7888f19188233946e68eb3056a20bc1b8835104ba0de416d82b908a21814336883b0e35114641d8be1105e2e640438f111e3231046728dcd1d660de416d82b908a119ae33588e191c2245c37e890e905f2e640438f111e3231046728dcd0112022c0d78115021e20ba760c83b0e3911462288dc09d67022c00c802901120d3c0798371022a06ba6e6c0871e223c646208ce517322f8441d808b0332373430e861705720c6c1a74dcd810e3c4478c8c4119ca064c0cc883b037237346d88dc10e363b044174dcd803200a45cc80f30536195c17186570cda021c04480bb00320084119807c8e871d0c401872c9b633acc4704ce5978a056c6984b999e320fec1f5808719ca2e640ab849717cd339678c815319251f363e683e097c3022c5f08ce699330dc41894be1810e2f84620c3eb10c70fec24b483b87f60fac04384971076218c6208be1993205740ad8be099332f9c0ac8db09883022c0438ce490c73c3c0df881890773c3c0df883b103120fe32b866a907720ec78783991b820fac1fd8497037a06fc267808b010e00640148be719da054c64c80f306862244097886290773c3c1cc83eb07f6125c0de81bf00320fcc014879f066e12d4079883f10763704244885e907f022c043808918822f9c6768dcd1932060c0a9883e8e631ffc398466f8cae19ba672cce5175a05c46764f2984f2084c2e64f2187f60fcc25a8f21095d3c9e3a28f25900a1f9a739c6571ce53c8e17f8e729e43022c044836b021e069242fc6f110bd3c7e3208f1d8ab23c2a78dc36d0e1a0e8a78cc08b19cd0c2614c812f06113c5e14c83089e2b021c05e4f138116022416682c9034920463dc880f9022203a788c1b11e1f021c786c08901793c2e32b82fd0cd13c262378183026d114633584509e0f031c09b408f811e000c09b4f05826e3c0e72f87369e03043c77fc43508bd3bf60f6807c8f3320043cc47a990221ea277dc37504f13be60ad8c749def153c105c20b0a593bd663f8b9d029a31d2779c4f90c653b2632b82fd1d913bc632b85570cd13bbe32b8ec89237243c37a891a9ddb0dac1d14eeb8cae0bf431e85590cd13ba61bb85d09d873b0c4874ee785ea3b961b6839e902f0b1440b87649dc705c46504edb82de2eda3cfc3731db51ca6394879e85530a5c1544ee18cb219e43714edf82ae331276ec29b068a0bb432482c08ef31fec3bc4edb81160a74342831a9db3021c12f8087005600642c481fd04b13b560448ed49daf19143604ed58b8609f2767c29d1d9d3b4e12c859303f906ae14d82ed0581069e0d382d903553b061bc8ec098e731cc0ad8c9e9da3192436047bf8e521efa767c36706253b060458089021e3b023f1c7fb0fc51ff632b863f1d9e0b2c334472b8cae190c17986688c271cac3fe86129d9f138c296479790161e5a766c6850dcd1e8639587a105893b2e3de877790021dda3eec8110fb93b2631e86689d8f18ac1714ec58c9a0b0a761c70111c13b0625581ae9ca70a747294ebf853a196434286329d7b0a6c15f42c385360b0a75dc087005600640fe81fb0692097a75ccdbd0d2236da75bc91712361bcc4704eb58ce60c1e14c83069ca71a147294eb38dfe245a758c56b0afd09fe33c86e484fb09f416b827e9d5f040c0944ead820e04a2755c1c9042d1d563fa87549d5310d42264ea788ee050a363c18d0312051c14e83150c3e0b8a15ec29b05791b0e36386170d8525c64b889cf064a275a752c29d0cfe0c62751c65d020e10d422e4e938cae18fc74b450f853a0c4a284c6571d45139e32b8e92874b196c10784e70a5504b628486190a1d049609682cd02490e861d282c907413a8e17e86410cd9289e50f8a270de628a2750c0cd02850bee17d82429d3f0bd41218e9d85ae0e7a74dc2f90cdd1e163c2881790021e921ddc3ab07751e1e32b82fd0cdd114648d86f911c1091612282d90dd11126224861b08a11b4630b8629088d09c632983630da209c440b87fb0f0d3a6615081091ca9091632c845d0c521b8a120c2410596091274bc2fd0cd93a5617f866e9d270bfc3364e918c7e199a747c0411d1b0244745c28f1d131ce4402878a849702141254e8790061dea742c7f50f9d1c9e39387809d0715bc1ff4e81823603ca3bac7d10ee939fe23c86329cfb1ad4319477d900a1df273dc26d014539e60518e5d9cba1df273bc47d07fd39660208e59012301fc0484e758ada09ac1254e738c7a19aa051c081014539c617b83a28f87200c3e14e6f8bbe15f2736c56b0af939ae3bd88030e6d39a602f80a29ccf021405183d70495399639b8e6390061d0a730c11905c5397e40187569cbb20143a24e5b8fda1f4439f4e5983ae1cec3b8c7ff0ee1395e276857c9cab196c10582e29ca70dcc18d4e51885202ba0f7c1df03de00d2727c2f7037e04aa726c6590b92084c2984e4b820e1172724c4e10a2907a60ed81e90069) (q (ReplayFast.packedGroup 6 0x30c02580fb091a268a7b8c303161e2c2c20180871b420c146878f4b934621340a3849307fe03543238f9c952b021c1488263015e008c54a814f1d4e343a54aca95066506ce0d9899e9c8b0ccc09c8e5f0f612ece1828da4933f102c6fd41b388e2032420183a1081610241eb8a030706296c2bf87e7100a1e2c0d9819f133e053c67d499f8706100c0438409133e18244d1884d09260ffc32385770d7d06ce7d884b5010e02bc0138f4b0365296e20586931bfd280e2058d3e8193105c20583d7140603245c98c67185a31ac3498f0f1e9d280e209840b07ae38ec71b86931e1e3e42064c40b081211c45d98383019209ce6048f4f0e7e1f443c8829104c63d840bc819f1376344a064c38308160f5c5018179033e3914349857f0fca1f9c3f587ed100620143fa87d10eae1e2c3d9873f1e9e0a4c1488a5b176a053c1018415082e0f641ea8333066a0a64174835d026e0c1406482729c8b30344dd8d1694070e0c20a840b08120f5c7b084b504c6280c349857f0fce20147b64a038742280c7224bb381120f5c6ac8d5d179a1a4c2bf87ed0fa21cfc7b8815902d633245d98c829ee30f64049408f885a105420b8413081610240478b191c6e319c7208d591eba0e0c0bc819f0342344c0a789bb1812100c7b48f9f196a1a346638757100636943d88f7a9377053c1c18f4f0f0b1ce4402876b036d09ce162878504e5023e2168415082e104c205840907ae3dc42bf87e50fd6200c3fa87570f66023c0438403137629bc5368c6318d230b423886d71eba0e0c2578179021e3da460d8161198e0ccc6118303028e125c01880d50d563e8a4ddc9bb1f712a561c180870522098c05780231d4e36841828d0e93770f5c2bf87e7100a1dac3f288030eae1054205840908e23ef454a89bb0dae3d742578179033e068432e8f691f920e0c0db4fc9829e058463b49bb870610244dd8179033e3f1468a49bb9eb61c1438381b3937606cc4cf4a95882a102c2048a951ab63d740bc819f034233247b48c8302aa331a047c3d71ee215fc3f687d10e7e10b420b840b1f22023c5c98f4f18593e46209840b180a3d3c6aa408f885a0f5c7b8857f0fda1f4439f8f910fca200c3ab840b08120f641ea8f5d02f2067c0478f4f176a053c09c830517b93f1e7a78bb51f8b053c0db408f979a33240ac808e9f2310542058d5b1e9e302a7b8c42d082a105c209840b08121a347b884031f223dc4346842d1f7a3ee27e1c4131bed3f06275857c9f7f053c24b84771a1d3ef620184091f3e3eee20a840b1bf93e465378c6318d211c47c84f719ee210b27dcc413081637da7b8c4170816312c3468413081637dc2058bf3082a102c2048fb91eba3ecc0bc819f0c06102c1eb8d3f19f637e41c18f4f1ee21cfc2be87d10f22150c1494fb38dae3eca7dcc40907b20f546ad838302ca3d3c39f87370fa2200c3c887570522098c7b08179033e345409c8fb7860a369a7dac02707fd3ece38e871705f20e740d18277096a0fe42e94fb184c60a427cfcf5d03423e7a3a8c8050ea13ebe72782f71f5b0b641ce4f018cba3c027d5c71d0e2e0be41ce4fa98ffe1d4a7d3c20904f50c5614e83149f4b0bfc1714fa39f3a0ffa7d0ccc70ed31d5c4018769036d3e7e23886d7092212bc77fc65d1dfd3e762bb85750c653e6e0cb86ac9f33387c34b8e1c9ec302247b04f979e5a0b8c33287209f2b005c012825f03f53e4e023807c9f233d7436b84911e0212ba7c7c68d1f1b11c424b4f8b87060e8412f897c9f13180c2e94a038b86097c5014f8780620ffa7c2c6e1096910b62168de69f071b5c2e94f818c7a1b127bfc67f06293df61d786329ef70c141994f7985ee0e727bbc3051d423dd61998f638ef6200c3d84f0785ea0e7a047c3d907aa023a750c3d907ae3d8a6a7ce870fc9331e1ec83d51e0d32060a7815519012f2e6a6814f1a112ece0cf8f52973f02245cf819f1766331c0ac8bca973f353c5e58bb302c211f47508b9e9a9f05940b8815902d6353c6638f5319011d063db87409ee7046c07a4f4f87b23d3a7b8c3d907aa05340474f698dae11c420184931ed212ba7b7c6030da6174a3b6c7f50ed93db63c582909ed71dec4018788976705940a78bb29ed3110c22f4f67802e00947a84f658cba117a7b1c30504993d860578f5f80c203027aec4710d593d6e23884b49eb3100c23884b50926125c36e8f578c8e1afa7aac08b1ea703347534f4780723d1a7a8c3350546097c0fb4f4f82ca024a7a6c0cd08fa050a7a5c82f0c113d2601c80909e8f0f5c7994f458cba196425c4f438cba1964257481785a618bc29546638cc618ca3aec2a303f9061e3fa875c820304e409d8101102e061a7a0c4db17913cfe26d8d408d5b1b5c25a46a18d421ab43194f3d80ce0eea79dc2790bad3ce61108e8e9e6f074412e4f3587d20f8c301851f0b99023e3f287ed10061f443ab873f011d3cce78780909e631a5c0b88f2f8afe396c0494f2d87260e6c1714f2b87ca0fac78cc2a1053e00d2787ce5b0afd3b366208e509d83133426d8d5e9d6700e41128e8c9c93147c1dd4e478fa21e426e6c197096133966728dcd098213347234dcd99ca38cc25d8e3a99cb130c26c84cf1c55326611d811f00f931060c8819505c52f861028e48896f1f443f644b3896e0fbc2594b9987e20fe4258482f8b82) (ReplayFast.packedGroup 6 0x300c0ae816f176a3d345d0448d82b205ac0b88d1687030e04044848d180a05640b58d0f1ea632ca246c0890f2610242388f5d1e8a3e143b5848c8f2730240ac816b1a263d4c65a476b88120f5c349857f1e8e1fbc3b587918f6e1e4a3b5ca5901120a4414982630432087c0578bd70046005c012806b00d2050c1718bb504be05540fb82b117411236606815902d612321c0c409016a0e141c08b2f16fe2e1c0b88f5d16f90e06197838508121dac1c087911e8e05c47174791980630340ae8f9b08fa2ed23b5cc051e8e38da1c0c4091eba30347a38e428203023c05a842d081606cc20983d907ae04045978b7f17060e047988b7c8703102405a83d907ae3d745c3837f8d263cba080c101085a102c047841307020dfc7158c051c6e1a5c7a3437f885a023c0808381081606cc044840907b20dfc58a8b191c5e3024049873f0fa21e443da82910526098c10c821f015e35fc00b802500d601a47a886951c863cb4501437f885a023c0808381081606cc044840907ae0dfc205840907b20f5c1ea86930d2e300c71980931f361cfc39b847d0fa2200c6868f4b0f021d5c09d8d9f001e093a1c0c40b03660224209840907b20e046028b0b161e38dc7a380930d1a1a4c39f8e3b0fa21e44148829304c608940578e3500d601a43018f2d0e3a1b647cb4381881606cc2048f5d1bf6102c044840907ae296c1bfcf470afe1f9c3f588050fea1e2c3d982910526098c10c821f015e3d9c5eb4101811e02d4216840b036602241ec83d70fda04045978b7d1e622e0a080c42d011e02240d9840b016a1fb420983d907ae1dac216808f011206cc2058409016a1fb41bf8381070a0df40d8841708260f641ea8a03161a2c4c58b8c091c861b5c7cd809307f211f439f87371a261f444018bb30f221d5c080821b051e0f2c1318f891c792c36047842d081610247a38c0d0dae3e6c23d8b1b0d8a18f4586871e96371c74586c60316130f2c6034a0388161a3450186971c861b5c38e8603079638f2501c40b1c661b5c501871c8fdb0e14209840b08121fb45bf8f5d170d1fb61bf83810826102c1ec87ed180a38dc7a3803901260c8c39b87390e76200c40287ff0eae1cbc3a98b091a1e3a9c06180cd01ba32ca584c40b08262c3458480590362105c1ec83d51c891fb61c2840b08123d746ff41b381121054209840b07b20f5c7208c0b1c72065c7988e310fda05640b581b28fdb0f5c20584151c82302c20484131c72065c05a8b850072024439f87d10fda15f4275873b0ffe1d4c39c88050e5e1cdc40187570f223d1c1ec8f311c62022458d82910526098c10c821f015e3e546c04b1b88261054205805916362c7c0d8841707b20f541c0832306fe0cb45b48e458202086c03a4b699a2a3a9c0d980c301b526ee1e48b68811f10b42058dd5085a104c205808f1bed1f3e1ec83d51c89023e216808f133d09ce1e48b82811f09cc047842d082e102c1eb83d513761f3c630869702d23dc254ac04b019a03ea3e7ca950816067c3e7814f02d234323e7ca95033e05e41c1840b07ae0f547bd8f910afe1fac3fa87b30f9e0ccc2458f4a9f3f2d2c1828b5a9f230e0c20483d907aa1a3434986971c6634347a581390eae200c3c48f911c5a180c7d94f91852608940588b7c9ef7105420583d707aa38c434b8f718afe1fac65cc7f50f9e122a54ac383010e105420b840b08120f5c7b88cb918c231a434b857f0fd61fd43d9833309ae31ac36b84b508fa2a527b8c14f02c205a468bcd0d1e9a32c265cc383010e105420583d71a2e11f47b88cb90afe1f9c3f588050fea1e2c3d98333060605240118fb11ca13dc61c1840907ae38c434b857f0fce1fac40287f50f161ecc148833304c60c0c05780230291345e20480b10706105420583d71a2e0e0c1eb8e311a2a1a5c2bf87eb0fea1ecc7db83329a2f32e42bf87e70fd620143fa878b0f660ccc7a584d71ee2345c1828da89ee30e0c36b84b507f23dc41828b4b05220a4c13182250ba6180c6884f7196b60a441498263044a174c3018da29e9734341828d9e9973102c058869707922df2501c603079638b24ddca03085909ce047842d0826102c1ec83d704e61dae7158c051e6238da139c08f085a105c20583d907ae09cc5c98c611e62319a139c42d0816023c65c8383081209cc216840b011e32e41c183d71e9605e40cf89bb0d2e15fc3f387ed100a1f443b5873f1f8d26ee60189bb1a193d2e216808f1e951d9e3e987669e97102c20a8cb91e9610247b0825f04ee3dec1c18f709ef705940b48c029ee325f41ce82f712493d2e1ec83d71c623cc46054cb987b20f5c6ac8d531e622f3254ac3131845123665c8f531a2d06ce68a8f53196d03261e48b7e811f10b420b841308160f5c04783a10192021c20181b318c6319c6168c6b08e20e0c349857f0fd61fd43d98335029e058424b84931846306c32380cd0d7e19fc0a343358826102c20b8c6308e210546348a6d14de100c043840906660c0c19a8f4b18450cd6205841706270c1461c41b38192100c04383a10826102c20483d7036638ec71b8d550d260e142bf87e50fce1fac40188050fea1d5c3c587b3152a05e419a814f02c23efc6878cb308ee012c06684930136051c3238312866b104c20a840b1c7210241ec83d506660cd41518f7108ee343c66381371966))) (q (q (ReplayFast.packedGroup 6 0x1e9c16247a38f4a0b12391c7a30589005639180148e4b1c9400a4bb3882e02047344ba98cae3c8a105c65b04152e7e32d8ef68dcf10f4373427f8cb209fa5c1c2fd1de11ff62a487fc96fb1c347734b6981163a9a58fc6571d292c6632b8e90962f195c74d4b138cae3a5a0a2c08b028905060458140828f022c0a34149811605221dfc3ab077d0ede1d583b6961f022472840af811202ba371c6590dc50c6e14e831a86330a7418c46eb8cb21baa372c6590dc9050e045814288830eb4220409b810e026a336c6570cd919a632b86688ccf195c33346e98cb21ba206bc2a101ad0b0614d82c08a5b196c29645318cb614c2294c65b0a5114ae32d852a8a5f196c29743bd87560ef21dcc3ab077113a61d784e8839f0a7c0e748178cba392a22dc65d08b5118e32e846288bb197422e44618cba1182312c625102d2c363878eea95a7155c7494ad180fe054c0638f05012927be171811d056203ca4cfc42107fd0cd623a83348ea71ffc3a980dc8fcf02243f347f787c60fbc24947818fa21fda3acc6cb0b69123621384711b99117e031806505c509ce2b485b4811f09cc0478dd48863011c64c408f811e102c2fa8de2840308dc17141f9840200740fc437f83360b8a19ac4730c6509ce0478273066a3f0c139808f1bce0cd6205840d0bea389211dc23b05c50c5e393875e84e702240478273066a065c05983170d862c5c205845f091a1d6412f8984862f0cd4059819704e6022404785d908120c5c246837f15a61b5c356847b04be0f640df892487b31c747c0871e86ff02240cb848d0bb210241ec8ad118023e6436b86ad012611f4218873f1b32342414387d10f023a8219ac273011e0dfc58b840b066a0e0c22f875902d20e8436189a28eb31a5434b8e4288bf38bc2f98e32885f20143ac437f885e1b5c139808f0bb210247d9845f034202ac2e985d507f215dc32d837f095d251e4a3815d02d233224a3cd53029e343222fc409011e09cc21785d91f661b5c25a84b307f211e423d865d0ed61b1431e871f073a0b3422f478585ea0e72217cfbb04e60c5c2178e1c886310241fc847d0ba634241318f771b3110be2688d4c862f10bc0474273811e0c5c05a8785162e10c420582728863023c58b85f3081610c23c2c40908e20c5c0478f9b16190f5e32f8720862f023c18b83d7162e102c058899f0be610c61e48b8687af0c5c05884710112023c2ec8409161e1b5c7ae8fb3162612bc0bc819f034202a434686ab0cba3da41eb840b08620e0c3c28125128e1c444a547858cba0fdc2018097092610d478c8f9c886319742018a931f3a10d424943d7811e0f5c5e58c810bea342a1ebcb190bea35446858caf07063e8218bc08f0862102c18b833507ae059460485f318190f5e047843108160c5c7c583359ab217cc6ae4317961e10c420584710112023c2ec84090dae3d747d98b13095e05e40cf80ab0d1a1aac34f831704be0f5c32e83e9092610d419a8f9d1f922a4a1ebc40b13de0e0c3c28f4f176a0f5c5ee4b1b809208e410049ef999234a418287cf050e27ba218cb0f173e10240478b171eba067c0bc85d91f661a342188b199a9a34246cc838307ad2c5e58b8e1f0bfa38a258bc5f30bea388a589c6d71eba02ac2e94b0f811e2c367dd8ad095a710546fe4ad195a2387c2078e2695a3177c2fa8e2094df29bc5e38baf02a22faa537ca6f029a059c6784a6f9a6a056c6614739900a1ce252dcad115a60b8a501c3ad07fd26ee6eb86911bc11fd61c48de08fdb022c7a647eb8fd6303c0ae8bb88fd705640b88d188fcf062c7a947e18d0611423d9c6970afd1e4e74482928ef73a24148476b8db209dc2e94317853a0dc418b47578eae05940a78169176d1d5e3ab817102ba2ea23abcbcf02b2332a216c86f112a0a0c446437f86fe1b121ebc3050f9d0f5632e837f8c36117a19ac435088a117c16a83138c663e741d783fe82030e0c148408f885a0404047840b082e311c05a89ba8203023c2168415082e104c2058409020229bc6318c6918ce0dfc0c7819318460c4c0ac815502ba2e4c60d8c611ed2100c2388493092e191c22186bf08be1b7425743138816105c2098c63031e308c0bc83d907ae0f5419a8c610d2e15fc18987e4866b102c20b841318c61054634876b031e308c0c9817914de10241eb84031f1a1a342bf87e50fd6200c3fa87570f66331c60d8f6918d606f41c283348ed7063c611817917260f641ea80930e6e0c4e4018757062604e21bfc42d082a105c205810118d2104c631840906fe1dac5c98087070231840ae816f18463d3460d476b82b205ac0b88c2318363d54630437f885a105c205810118ce1054634841318c6023c20483d706fe2e4c1c08c610d2e15fc3f287eb10061fd43bd87b30ed6021c23e81450d5a0c0c635838506651dae205841718461dac635838506260cca3b5c40b082e02dc59b841518d2104c63184090dae1ab41fc876b0ba6180c1e58c648ed7308c1318ea118710e067ae8f5886ff0f641eb837f1e6231821bfc40907b20f5c7ae837f18d5040604780b3020106ce40087e08203023c2168413081604040bc81970316343c602815907b20f54049873710061d5c09c83051b410406216808f03660224209840b016a04043b58381165e05640b58b4b1ea62cf23b5c48d1c5605c4602448d891a) (ReplayFast.packedGroup 6 0x13c07949e593ce151429f89e493cf279c2a18a24a0bb117c03e505b847202ea82cc569081e1e9282bc5df0afd41561cc81c08f8b019c1dc449b810a1f1224ac49507ce126a73bc26905221e2c3c4877d1cc639dc7f5409f85221e2c3c487391cc60244000809ea0a705340494f0f9e1e0252725ce4b0285414639f874b012200040504ecb8ad6093a116c2eb0459168e0fb81fb0aa61caa2cdc59b07d2168a1c6c47d0289083601a8f19041a0b8a116c22d1d960e3233dc67b0cfa0ffa1b1c3630765413e135824ca09b019c3e0504b8806124a824c71f0e3a18f45894e5b808213b472d50478cee3c5a822c70506ee170c13f50438de641061ad838aa07f16f4374503d8ade167a81dc67908a140e6238842507fd40de02080909cb313b472c503588823dea819c7a50fca15fa5ccc3f1173212bc1bc86e4a0631de43cd4fe39fc63322817c471202140b61fc859ca05711dc249502987f2124a813c04b013540961818477028d39a62128e68a047063c66450218cae157280fc7250e754076357901b892e0fe42cc475d82f21eda070c75d01c140660e28014a02f05ec05050158d5e1242809c1c503ad404621384b09cb715f472d80909d27065c749500f807e0242806c28f014a402e7318788a01309a47318e871cf6401e0058feaa00b148c1715003883e0eea800ce631fe93ffe011807c9ffb11f40d64ffb8e4e1d2c04f4e27882e389a7fcc56f0ba51fb60cf87ec9fe719347f94ff784c609327fac05f082e02827f9c1f31d791f162b587c49fe31b5c2e6498b84fa262a7f7c26d01493fb61348feb8ad6092a7c8c1471f22050a7f4c23903f939ee20e8e7a9fcf0b7413d4fe5892e124c323867b0c651a160638fc886e71a141b986e49fc70dc40a34e6f9cf2373211dc5691cdd08ce119823a9fc30bc41604fdf805e030c0fe82a301b53f7613a827705c53f6e2218f7a9fb306840d182e29faf10f47b24fd5819a051a7e9c42707fd3f461ff81470d0e0c527e7c0cf1f9b114c2204fcb83ca00d27e4c17d1f8f11bc09b4fc38ada092a034c06900d60b8a1bfc19d06fd009601281fc9f7f174c2a385d69f7b15ac1278e6b9cd6024a7ddce5d01493e261d58f889f73027405e4fb7822e0b8a7d9c07105c53e8e20d8fa29f63031c06e4fa382fe02827d0c371062939960508e6501293e6e20086b5088a12627ccc56f1c77022c71d4f958932051c7c8c3710fa5399e13481c51ccd3e2e2028255009a026a7c4c56f133d3e162b185850ac13da63218f689f03106c0c180a49eff03cc32780f49ef715cc2b886329eef03cc07a864f1d7937362b681c51b993dc603f856d1e921d043e64e7d88020ffc24b85731cf93dbe19a86330ae60ffa7b3c089085217fc2b785011ecd330e2b784210bfe330a3a1cde30e8601d27b4c2f3107d03f601781fa81ef03f400d80f69ecf13ec7a94f5d831602ba7acc47f0c653d4e200859914071ad43518335140618ca7a8c04f03f600bc07a4f4f86de1f4a7a6c7371cc63b327a5c6a90c653d1e2008f458d5e1662402c73f0e6e1c9c73188049e6b002c0514f2f8082071404a8f239cd61b3a784cecd0e8a1ce40494f0585de193c1604ef78dd61c72779c73701293bc61b986850dd53bae27f8ef29dcf138c2954ecd84d22eca753c7030d813a6e3f182c49d2f10d422e4de3883a378a74ac56f0bfe1672749c427096939860908e609d2311640894e778016027a73ac6d71e6939a636b84ae9ca3042408680348e93061c3a480a09c9706340a383150fa618a430b8e49889a1262722c0a71cba092a721c1c5049538f628f83b69c77109473b4e3980ce00d271bc3f90d5938d634885f30afd38ce27581d69c5309a47148745014538a63be80810ad609a43e280130495389e1348e79188d0e0621283809c4b092c3c187cc9bc7014c73d44fb839613ea6e6c26f0495360639b8092854f175c28882a69aff108c0368263015d35660e480349aa711a409c4d5182da00fc04a4d1788fa1ab2685c6d70e3927be02789ee9997031c09d4cc9819a050a663c4211987147c2e84caf88de200208ec0530141045608a811d05c5326621083b889f713ec28d84e89903108c03680ae98d7033407a4c65812200040514c478ad63026134824c980f1a141b9831497c309b45d947d983061f6400480a0979700bc0794bb98ad209b42da4ad188e2109425a480b80da1f02404c51107752016051800b04951b1e04586c6900702247664801807e2b423b5c4290ed51ffe2bb8f6e8d5b109435647fb88523e6a3f8c4251f091f660418f088faf19545f042458cb20912124c0850491093e042824e8a2f195428b45198caa146228ac6550a290936042824c8d9f021473a46cd8ca61b3a1d9c6530d990a9e1d483b2827b020c09e4135810604d209dc083027504e60418138826f020c09b40a58102029214bc297054d0aae14b82aa813f020404f40a78102029a050c0810141024e03f8092812b01fc04a47d3853a3dfa3e0c4211c911ede2128f5c8f5f1f043d747a390021e8a3c1c7b70f051d363db874c8f8b20143e24015900a00523b7c8050edd1d8e3e987628fa31fec3ec47cb901620223e4c80b0fad1eae40587aa8f6b1f443da47258ffe1c923d2c8030f491f1e40187f087c31f241f047c58f8e0f823d3c7cb07c11e963e283e0858b)) (q (ReplayFast.packedGroup 6 0x173e2ea83f10b9d21ae202809a906703340a045cb875601c46ac45c78b8e172c1ff47bf8ce61a6a3abc75714dd1e7e32780f11fc11a661b0910687670ff41f980891e5209f21acc10f035d02e644d80b911f908b60d880bc817302e41168ba9106508b61ac88d901723da4043802b003224041d9912703fa09741168b1f106508b643b8087011214cc2ff827d017a02ec45981b100e61bfc11643b381723da41fe83eb010e00ac00c80890b3209740fe905b221d0d6605c88fd05f220fc32088ea81731bb41ac80b911a2226c3cf8905221a2404043825f04ba0c7419c833d03a22364463835b05ce18e414b87970f763c441c540b9817223641ac80870112226c12f8399017902e644d835706b21bb404380b911f6097c12e831d07661ef4788838b05ce0bac3df43b38f3223f4043835904ba074412f831d0e1e24041d9887703ce1a621d9c08706b2097412f802b0032022410c8ebb03fa0a0c15b88b3220a180c13e40b986b2021c12f835907660c0c04380b904b9214e79b8296817302e438188fc8d33231c1738639052d02e61be885301720d3c14481e710ed0ece0438089076602f2154c63905510ece37689050766204c3d5885306ae0c8443543598dda0ff41f5808b06b223ec2cc86b11d4a1abc46888fd22421c0c46c890506ae1a6442983210766204c3d5886ba08e04bc43581b910650ece33b83570112446c1d988b30b4a09f23dfc87703ce231a34cc08b010e214c1908a6e86b323f4044860104fa22cc04380bd036218142bc86ed07fa0fac38a87090e1e236448289010b420d64338911f063a1a6458988770506444234cc6350c861a64463880d05ce1efc1c5511f810e00ac00c8259223e441458981fca23f00ac00c8643223e07f2893c5590f0d449617691238c923af2890c71105f239ca88fc8fd0a1223aa88ec63d0ccd446e2d586f70cee0d8a88cc6731e2d445e37986cd8ce21b3288ac34f06df0dbc18d511386de174a75dc08704ba3aec888c0b910a5443e01580191ed21e1c0fe510d81160d04752486583062192863ce871cbe093412483df001e04ea7ddc41d1f76373285cc41d218d3c0e23490b91e06024a885c6b3092d442633b86cca20f19dc24f86cc8f47190c882405d80b601743d142f385e60b02882c2f30cd9440e17986431d7944061a4849891e31aec2cf484f909e12244784869893e21a287fc3ab075a423287ec2f90e163b9287dc2911d120252870c64109cd433e1098280a1231b6c0cc84b48b6f37ec2db9091079a4382848cdfb0b6e42445ba90cf0c1943e605290dba0160a42867d04d21ad35e60b380928b6f37ec70b860721ee16dc2668e0498a70a3c17582908b6f42445ba806709b6351c05b8bfb0b6e1cdc81b8d79009208e403e811b201e32aa2dbcdbd21222dd486d8c5304da019c20785d91cc61f1c0528179219e107c7ad85b7077543de86b8dfaa1eb071436750f38462148c75546b98d7218ca02bc479095d015602a8056a1e301b401a50ef843e01d2876cde304da43a208ec41b023943ae13490b721d3402c14750e3809a438a873c3f70bad43960ce80cd1fa1438e128809aa1c3180c708475f870a1d7a86fc56d209d437634f8632857b0bc415e506980da108c83450db9bf602d486cc4db1a8d431e86380a2a1af0f046f750d58c52185c22650d387ee00d2868c37105c5433e2608e0aa19b0db421386e8a1970334664847f16d243267bf844701e9431e3a587810b6943162d987838f061fe2861c3cd1c213a2e74580928ebf1a5419943dd8e8a1ce46a843db87b600441ee90c3060a1d7c393824ea1870c140ae813a831303440c48142a1830bbc15e50bf856a07da85ec39906a942ee11781c903ed42e60ad8136a16f09a405150b58a0a13f431945b78a221b242db50b38732182a858c40f081a3832816c3e7205904a617880f1025142be10290aaa15b07244f750ab89c2145a7c3c08b09020c3c7c350a98ade100481c87e107fd1e9e40a86cc87c3140420282551d29061e041856b060a0f843d381870e4e429e09d800f1d95160620083f90b021262852c4352147043c22e50a18a02166a84fc64708954276358859aa13711c480a4fb380de3eca84cc7d90e6d425e152897880af015c3d05095862a051a849cb7521230f3c6fd499f8756267a847c06d08460ee271ec4211c7942360838f64a11307f412d4f879f0e051a00bc017004941c601781fc823b060c08e50038806026a4fccf6520061172077c0ef01d200d24fbc9f713f225e418f897c93f327dc190832513f12806063803f20e204ea4fdc29b140242244fd832912f1422e28f85d104f201b422e83be93ef25ec4fb832b13f942265008327064a2612500c29d053628044fb833112f541f614e829b20f90f5e35583d6a10f0f3c1e48de6858703c41615085879237b2841c4110145420657783d1147141a62df83baa0cf419c8348b6ca0ff1acc24a507d87321acc1a747d99cbe398c20d87d8a0f7180481e507989f20cd283bc10b006941d629283bea0e717bc2fd8dfaa0e3061c39e80948587193c161506f8d56192c24a422d86b20a0c101822ca0db1044052506b808e012c05d40a780be105c05350698796379a833c3c307a22daa832c3f907ce18042cc506387f20fbc830c65b0cb2173282fc1590125289603783ba93cf) (ReplayFast.packedGroup 6 0x67c898523f87922db291ec3c11bf948ee1e08df6a47305e465750c58ada43147e15237878e37e291ac3c11bd9223e44781d3113948ce0218161054a036a918c10708c148be8828bf2a21f0f046f5510587822fc2763c1c52209076615281d8862f0c5c5ce804317a90c5e020803f190d04d618b813499e30ebc1f283f70b3e443c2ce4c7382a633c235ccc7302b205c463c46a78d4e1ae230fc61f1d8d48b619689849a730bdc0934cf58886033c07a4a8d951a059c5524139826a04e400783df049d333e69c8cf502ca333a915cffd028d3e860618e6698e33e845b44c5d98e2413462e522981aa113259fc4d3167d489e01781428d8f1b1c0a15225808e1c8c07d82a105c5488e06680f2a44311e425c521f867e03ea90ec69d0c65486e35d84010b4148663118446a42f115425852159ed220fc31f81fca4270db42e9521186e2050a8add15b1ba9483e14d829f03ed48360a3920b81aa18ca904ce73107e190424c51d185364742903c1c51d9501ae03585209a1b05c40ac8d0ca40b0b5c2985203896e47c2900c64d1fc147fe03383bca3fb3ecc22c83be9dc705ac6f24cbb9dc632ea00ec02f003a03ea8fdc16b02e232f24f7c0cd13dd3c3e349816b1e1d47e6314844ca3ef195c32c871ea3eb1a348f9c6c90e3947c62b485dd0afd47be2b485dd0af9201640280909e6b024439f87370e4e398c79a8feaa18f0c14779c159218e3bca8f6c06d0771194e32986550b5d45b615a916ca3d70a8c0fb51e9811a0302070c00f038603828f3c2631d1d479618290c6a2ab11f48aa51e3846a395269cc159029a34e28f0c6c90e35468e06591a2a3bf0d9c19d87d2a28f11dc8a744138826451a8eec37f1901476e39f91d98f02459a8ebc3af039600d2811c5f3204547565508aa304653f260a68fc8a37b103c8de51d386460a428e8c2ed05c5473e2a78606a39b1a3475851cb8832451a8e4c15701b9471e0678446a38b11c43f851c3860a437a8e0c427032e02ba8dfc5c30b9215728dec5690b6546ee32e865909653896135856d038a3892401c2771005198e17182010cc615728dcc2b501ed46de0c58b68a36b09741aa51b38f3e0b043248494a3630da41cf51af86d209ea7e2c17d1f8946b621a881701e51da62ef91888d0b05f43b48684a357192c22351a982c203728b2c02f13cd023e1319165011d469e1b686e88d0f1a1c18c51a58a4e0efa8d1c0cd035146860e584e8a33f20248b3519d870646228b8c26b22e1466e10c81fca3330c140a78998a32f1b743455193a32607f28cac4030931464e01780faa31309ac148411f823e46227f3c2d91fcd46463f280051d0e3faa8c7c0d10069463614d829f03f91c8e0238117019603d2133c235045e0b8a132c26504ce1c8a8c5c4450c65462615889e6a30f045c0658112a30b03ec03d9070a30715ac721418788d205740c3518189923b02802c431200a0eea8b3c56d22cd45ce024823522e545fe01781f68347068c8bec277190145462119150a2f709446ea510184d616d2819c5690bbe40ca46cca95080611dc88f910111b145e600780e2a2ef008c0548b68a2eb04140688b689d5709dc0d18b0e840308c410045218a423aaa8b9c2b103ed45160a7830521be0c5c8a251718706053c1828291218e1e228b7c383060a28528b6c0cd13cd45ae23b8144a28f020c8a3513188fa44c28b4c2b5024d459e13585b2a2cb05e4640516387120a4a864c40321914586024825ca2bf1f1c3f250e588ee43928aec4771fa9456e0b2816b19054566044806100923c627e5c1f51f9503f600d80fca2af0a6c14f81fea2ab067c58780230291454e1f383f90b3d454632d865d00da0efa8a7c18b02893216200859b0b02168263ecc8502e205b463e4c859a6a05ac642514d886a111a8a5c65b077d3f0e0e28fc29edf10047b75149880216641fc8490a20f0f8c883440d881a451e23787a4a28b11bc0be8138a2870a6c14e8352a2830a8414e81468213042408289e6a27f033402782b501f544f62408f58a2770f9c89cc3f90b41439604490e51ea944de00f803303ed44d621380aea2670ab40fc5131819a0522897c3e307e21682896c06d08460eea895c65d021e0b8a894c6170c4e142a810c65b2041445e20086bb1f191d6620c8758a21f1914285501d856a07e27bec10b1ef931962088c649f7709bc7dd4f0382b63c0a500c15314013cc6200901c9c4f017c7134bb98bbe2ee203fc07f1e61421658c910e87b7004c1ed4e9187a64212037c06f1d2142ee02490baa2130d6c88b50af86c2442229cc539215d41d62109074a08f0d848234d17831e345a3ebc5390fad449621381a306ee02ba88fc403204d446e20190e2a2230d1489242c385e20b0a886c1071dfd13ee2ba84fa8dcf19743734b838c7e2e0a883c3f10b3d44162b6824e91e3100447850c988ee267a85fc477092d408e1c482909f2b1c943a34f7d820e115c8644f29822a03ca788c047023631aa774cee90b993aee02790be9ccf063c6acc47d02852c4e28081fa94df0bfc41f4905883e0ffa480c7710efd23f6073803491f711ac34dc613100e1a6a475c3ad1ef9236620180cd08ee3e54664468582961a12468c2550b41231e0a58fb091671904333489b88fa408a43bc4032055028620d80a08e5b1cb4731872f0efa399a2eac3411e9d)))) (q (q (q (ReplayFast.packedGroup 6 0x2ca61e48b74964f189456e4b1b86ce1a2a548c04705360a847404a3d95ea2af45568b1b147a2a6c548926a964b14448b34a9180922a441e68aee947b294431281c5206e1cfc39b87271cc61b3c57c8a3d016a299c1348ecd151249e251ed081147a202c05d4b1b8c4a02dc9354b05811210a47da8b0e95d71874318829b0542111c07d4ae5800a1b3a567c4251f052ade14d82a11e312ad641f855c9553022414f82a1075643c2553c56f080240e2317c09d04d218bc8268ab095230a7c14d85011fd12a3614e82a102812a1e8078e8114ed2a0614e8a738542062c0a04a6b843e479a509c6cf04d6268e7b5828e8c4b189457a8abd16360a7c14d85f51426268c54d915900920eac56b8a6b0e7e12dc1e1823903fa13ac7368aac94d72c6c4d18a13153645641fa8a911552414c8a08a869347268c0604a139346030455e8aa90bea284c556856b1cb62bbc826927494272aa455e8b1b152213245758a1300c2109c057819f150e053457c8f2f1559284e55490370e7e1c9c1319183155927c61e08a6a8c4b268c31280bc8c5f29cc135826d14c518964f882d1058e0a7414d862507460d3c4f88a910d762b3a312ca810e7e391c593862f13e22af414e829b0d62284c302862507862a34148828f06fa0d34129912d16092a365468b2715222a9c55e4a8d8c5e2a044f886b11522132439f8e47164e2af4200829d05360d3c7c6837d1652462455b4a81955227c45488093206e2a340a6926315ca094c5404a1393e21ac4593862f15222af439f8e471656284c553c4d5164a09ac55a4a13957a2a444f88a130c5e1ac439f8b270e4e13245538cc788023e32595c29d05360a441be834e954f2ca455b826b1f8627d41298aa6964f284c54889a30ade2c9c3008b1b160e3d7c0cf84c915d52c9e59382d1058e0e8c14e829b13e21aec1a74b2795222b3e26a84df164d18be55e85fd15fa2af44d18a130bb227c45679263165615bc7af84850bf617f45548a910c5e331c5568a8715ae299c0a68f089ebf0b4416a8429160e174c36b81a896572af42f48af896471bac38b4acf957a17a457c8a9109aa2b3a58dc9a301792c1e7af8b0e959f15bc55e85fb0bb2284c5918cc724e52a365548a8d13e1284e54884df14252a360499037151a094c5724a1393e2284c35d86b1152213545934a13942627c414e829b05a20b1c169827b0c022b3a509ca131553268c5284a1393e22a4414e829b1426024c81b814d06a6094c54692631501284e5098aa913e22af4131829d05361cfc7238291051e0df41a6825315de088454d4b05960e088454f43c387862bba509c2d305a209ec2b782790852284c4f882d1058e0a7414d8acf87460d3a554c9f105a62af4168827b0ade17642fe85fb155218bc1698abd05a209ec2b785d90bfa2bf413c84291427284c93a462f8c5e18745958b230d621004478859904a6142a509c2d305a218c416a8a12955313545484a898bf63ce250ad00b051527c616882c7073a268c4f882591596285454480bc94e729cc1348aba95130eac12c9159018128564d180bd147a2af45488383053e0a7414d804922b2230c467832711ca164c2c681fd11be08e42fd8aee93e327c45654a138a3e3fc484549f185a20b1c1ce829d053627da4dac2530a022c6a469c8c9063e234a4d1caad15222aa402289a3080a26d412b809a936b268c55e82d1155226d405882c7073a0b4c168827915362b2c5338255070627c24d1cabd155226d4058927705a20b1c9388a13073a28542058af51596299c2fa838304d2268c87c4a1585a60b4413c829d14d62b3c134916f09aa2a249318b0494270114317861d053e0a6c12881ff03ee08e428349b595522af493e927705a60b4416a8a9115ae02c4533827904d2268c5d9874b1c8e284c7fe8257034a26d2509ca9105a20b1c14d839d15960e0c1458a1303a6285293ecaa924ee2af45488af515ae15ac205927d24ff02c4533527d838a09a44d1805f1c893c6602580f286570cac4e64aa9817e021c14f82a1155249fc93e80349553012c5544ae585a20b1c14e829b06960d4c35883a295532af478c82d5058e048c169823d15222a6c51c8a7d043e2aa4572892324c6052c5434f19810e013493f8f1924fa02fa940c383233149fe1d58a3ca4fb01b451e527b9cba460a554c163124527c613489f0942f290c10f8aa8942b0a7414d89f1142a285c5098593064a266293bc08724ed49e656b904d15dd07660e2804303b149de0228e3894af0f0452b4ffd85a20b5414e82a102823ff48a0527587822b5a800d0010e6d49ce1e08b04a4e30f0454f4a71879a29c24d1c29d054205e40bd817f150e268c575526f88023e2251eca3d24db0f1456b526b879e28e251ec3c1147938e614f82a1075638e24d1c47d029126664d1832713311efe31c87bea4d304ac079526784ae21aa932c0770255498e23b9140a4c303d417880faa4bf13fc7b75253a10e2daa82cc3cf24a5001e003800d20b14976066830f028d496e1828d8ca4b31c8438e86650db60b8a92bc0dd001e3faa92ac64d0c65494e1e68b72a4a3058c5fa524f83a647ba926c3d31bf141e627f907897972f2c75d524b87922cf28d9c2f1236549261e48b2ea48f067c057501188fa067c80851498d5e4522922c6e716d1490e5a983c51ae549061e08b6ca263) (ReplayFast.packedGroup 6 0x499433b4123972a1e7c178812322463e2c3618711134908a64b389b1131e26b44b986990b56080c142881504e21ddc04e822900e602fa091c123175b06fc1d041cf8de226c2091cedb172a2eb414d8ccf05b63cb45df8bd317b206ec639879f010e01dc5f78123039e07844bf4bef81da021c3cf803307ca110412d809a97b301dc76090ff10a12f4e178829b199e0b6c796812a978b37549668b669787269c2a18972977f0bc414d8ccf05b63cb40934bad8376333c1b582f110664b1a5d5c4050b312e56667836b073a3b6c0dd879f037e0e849648833199a1d5c24a90290fee1abc38985d304be2e545ec8bad1756053c0ac8bc297572eac0b28cbe975b2f145df8cd9175a05946604bbf977e05946684bc5829e05645e28cd917a52f666d78bd919b233dc69d814d17dd33662ef826b13e92f665ec8cd9029a34925cacb951bb933360dd8ccf06d64b2441981bf0f3e333424a8dd69d83021c7c581ce88830aec07380ed053619dc8eb83f507ee43fc2204dd79bae4b146a0814f19f9375e6eb8cef02a234ca666c08725921e7c1789123199a447c5d781e10cee01dc7274ccd85e2448c7c581bf0c9206ec667836b259220cc076839d1db61b143148ccd00f6079c04d91a51d81333676d839d199e0dac0df92c9037620cc1d087110e260bc489186491f161b14314808701ce03b47f9809b07ca46946668fcb00ee3b0605f8c8108c64aec4a389b71d814b160b4815d1989380626a8e009fe706fc1d087130e220bc40dd8ccf06d64b244198ff3199b27942b28ccca34b0f8c1f384b48fd71fac6ec4ebd9bc237642638dd4999f0bc415e439d85e20da415ec1bf0739073e17882bd1d7a19dc30c81ce82470bc433b8035057a01240914cc986d208448e84c7385e2039c9624bed80e210848d2451599923b6a0d9c1b30a292eee5dd8bed02ba30425dec1c903f52ebe1f283f509252e566678bbc8d732e545d786b902da31ca5d7cb95175d346e0ac81711a354b361e28dd2994332845f6816d1bc94b2e82c8df8a5930bc4963c1bf024d4a8e8ff83b908420e926b0cd011bb605645fc4d378cae196438b46958a021592349c69313763772349c6950d263812666cccd1a6e33cc0a88de4999b4a8c666815d1ac14a8e0b4814f1a3548ae2e5852aa06b167c8a990348883110434586329db719641b691d0834b48ac0d24bd189d64a8a5decbbd029e2f425cad2c71db62e540ae8ba29db7055476d52c782d61ae2962c2c10c36035a915d22b028133261078cc8a5472204488854111fd332610a867683770bc41b3839d03764b141b392a31992143a951c3ef07ea4a8a962c2f106ce0b0430b83149f6b23f46df85dd1b6923f62fa85df1bf919de07688fc86c719dc3d4880f1f6a09ac1b151c980764722961c57707fd4b062df8c80a5470f9c95152bf9dd240ea95ec667163218f42cc52bb9a66375420184d51bad4ae60098feaa56f079c94c52b58d021b8a741c08908523a0a959c51122594ac63578494a55f1b6c1ba84b4a0530fa4814521d85f2482227cc4f91ef61aa427f859a89f316742cf84ff09f24872956c03d00e9029e0538e5d04914aae6c983051a014aa66b78cd3060a359a953c4e5039d3a4617c866c88c33a445b943b58dce00d41da811108c14a960e98d76a547143c18a80cd09023f42950c2d7059208f294fc277161d4a7621c8437028d409e2028257204d4a6e13a837ea5330bbc89148f985360bbc171486990d223e2505c8a110da0a1444549b7936e127c505529780da4704060529580ce01f2949c21f044a35da64fc16702be327a510c6c914414a0e20092828f7f0c9c3df406b846201aa209c3a9082514861188520a193022c8645181836246025dcc41d17714a3627e928ca0630be48184fe3819a3f8a7dac3611f6945be202916e9f9f11e47e751c5833247128c3c063230d3f5e320914c8217042c7eb4a938c4a2a4a58aca3d1629422e210908a854f10941534fd181163f427efc01b1fbd3f961fc8fe4a5231a041ff528f8f120a3a825c471209546f62ee91bca00b019c8024b25964a44b292fc4f924bd4a360e585251f854a2e3b28184a51309542ce4a138bc6284a943cee904f14a162e68ee90fc1415e2b490569e7309b479c43f187e216628b1c5f922c53fbe20e8fee8bd717ac7088e190bf236f22f5d2851b7617ac6e052858be617bc70a50f18b860ddc37246158c2a43c41334a21944e1bdc3778a2094571bf4515463185aa18c422e50e9a1d2028a50ac269142a42da11fc23f00f94976240925ca5071abc24b527d884a175c2e886d70c1949e618190de9e6b09a479a5273886a0ee2482c47d01160eac482527184ae400a90fce47052148662b485df0f65479e320866ca313067c25a516f84ae41ee358907aa137100484d513580c244d28b6c17b1fe9459e066921f22b940c638a85530cd108ae14b9031045545062a98b18a12b1124066811f0116185487886d10092117c84a80f1022e0b8c13381c903fa00d432588eaa12b112406686d11efe45b422384372129185630a9218a1e318c430e84469fe31bd43808a229fd3013c15a81fe975f2fac5cd8157175d3f0e2b884e89e0311c47348f010f6d0096024802500f93ed633b83069ebf1004357907a9e33056c04a4e81887a042c06b40a180a60282595c641107d)) (q (ReplayFast.packedGroup 6 0x2b544f5880f06c63c5c366828d23961e22195c6ed0e2a1c244f1840d0656201a243c7af101a10341c5c9df0e260e2a206c6ed0a2a13343df438b8dda25cc4f484890f7d0c1e14d89cf0e2a2742173c037053a0a6c1be82e7139a0d5c1c589d3069e19cc56a840d060e1eac40989d10e1227542609108881b0b4c168829b04d609ec4e1438b8e1e2742195c80f098242ba173c37d0c4a06c451e86ed0bb20b9c195835707161ef43dc87bb0f321ea440787cb090e1a34382870f0afe21f443f89eb0fca411c20690ae890f28f4376803705a60b4416382d5053a0a6c1a78ad5081e121c52d87bf24c6220c4428975150a04cc81944878af2121c33982a90a8a3c5c0ab896a890f220c4428975090e40ca2a2c639052e074412d432b853a18940d8832b13b60b9c37685450e1227742609109102241022a2c29d13b10cae38789d886430a7414d854506420caa2a2c29d053625b418f896e8a2b1c5438789e087870a7414d871313b6274c1928974853f00dc31582d305a20b1c37286090af228f458e8ac3164209ec559826b078626f45508253073e0a7c6ea43c3806e176416982d104d643d413d89bd13963a1c2c6878913921bcc146429f870a271a01bc515053e151401b884f07860a7c561484fa4ee2b0214fc545006e1764427809d24ee011414f829b016e18945498b0109ae017c20b8bb310d643a43a582191c8e07dc080917a90d7027458884d715420884874484fa4fe151601b8545109e29c4536484f957a29444278add04d228f4208856b1e6a0014000824b10d33974841484f956600dc1e68ab88a2b00dc28a46779766402c811464da06e2a6a317c78b0c431df472145cf8af2158e51e8adc8a8b00dc2718515a1022b72272c04d231900de01b860315ba0f3c26c8a44824f28e49368adc806f17fc58a85d9006e049c271c0b5164d049e0248239231a13ac8268abd024e135c4f882691559135e53682691565049e56b8a67155a2ecc7938e6c806f17fc01b80b1024e0ff45614127a09a2c5409383fd816e1892093cb0115420ff45594037a09a17fc30185d9006e049c56e43fd825629b2093ca51162a189405a81270e7e1c9c4f883fd088313646e043fd87822a7c558862f230504ae134927b1d99049e312829b054240dc5434037a09a2c54023803704ba049c57e8a7d155a15ac7998f0f0d1a450c565412794ae2962091c4ab06f2043c228862908c503c626984d71a7d01de03b8e4e81db128c3f04077837e048c178916900ed039e4b98545135901de091812b024e19341a18345058603b444b807701cd03b61d783f70a16143430285ce81cf049c1788ec501ce03b401a84e50256193433b850b01e2181428640f181e2048c1a287170a2a158a095c12305e245a409543f3875a0f9424b844e876726bc37d89ac872307d40f2864d05363f2c1fe898f107504ae093864d0256142c0918337024e0bc4106812b1d8a0e4407380ed058601ec310862d075e138c27283b31dda0fcc1b6807702460d1424a80f1006a215c4278f21102e21a422043f38536474422f821682570bc4093812b07460b5c953412b85e2049c76280e7025603b41d1836b1e360fcc2598f2121fe01dc01a43f385360bc40918337024e3b14073812b01da0d141a180f105860e8c16d83b306d63c6c2a384950c9a21ac03b898f07fa1a2c475803507e6021c42783bb088248c44db486b8536215c03b898f07fa00d441dc68b11d504ae17881271d8a039c07682c300f619340918343068a0a6c1d18369133601dc16b82db02564a9c01a45cf87ca167c28643b39dda20ca1c8d027025908361b483a2825743fc4d540f182464b2415a80e701e203b4093864d2062195c1a18337068a0bc414d84951c9e1e8c7b48ad3023615241c8870b076621ac41d8a0b134a2264503820d04c6173c4e082851a6233b46e8814d025522665f38bdf041a098c13585cf182508364f988990419282e813850c936f12744db8a0986da1142106c369199208324d5c3af07ca40d4286477786da1c2c1d1462393562f249288b9c88971a0c73f412997622fd40ab8b9c824f282409481230686282416180f10c9e1ddc178829b102a049c1c78e610c46112a40ac049102905460a88edf18fd05460a8816318e92826091834314120d144d24461a0ce1182504c7771bea06fc79f49b184d243e24d5c9ab194e057c6a049ab82ce05b463f4677837e19da4d2c97f0912282241dcfd524ba3d621d9c83b0766282a4cdca0b10750ff61fe90d2931f0fec1fa803492cf11dc23980d690d70ebc14d91d108be073401a4815845e2ef23bbc1bf02460d143bb84948f3f0114435477785e203c409346998d32056c0ab8ba68d3330540a98cbc8883357c607814d1a310e761f283f70b410c2689791a5227212d215ec3c516b9048e178812305ae0af2138c35f061104ae2d585a91355048e09185330f4604aa0ddc3ed21cd048e17881230c9206ec388883e845314042ae41bb83761bb45d641bb972a333c1b58edb03760e74091899b1306259c4d8849f05e2448c0e892b7037e0e8438982288247048c095c79f172a2692091c2f104e2048c66782db1db606ec3cf829b0c86440c16081e1107e3cb409580771e1a110233bc07b025509c65ca879f12fd048e09180870f3e0bc48d98495175e447c89181bf03c2) (ReplayFast.packedGroup 6 0xdb438683a31e26469c256879692ab1c342e191a70c12163c7e9827c92a70be441f49438e1a112c19c836d0fbe255417c883f0c82254a3efc1bf1ce1112e1b6870d16fa277c76c839f0596112c31386830d02250c1d081bf21fa1f7c304860b0b1215823efc6790d021a0c30b85c10fbe0ffc4aec031003e03cc1f98956928716f481f85310756107c3cbc3ff0b1e1822225c36d0e1a0e840df90fd12be1c341d081bf180e43f44aa836d0e1a277c5be8ed9074206fc37287df0b4a11441cf82e5059a43f432c80371286112c2c4895d11d620bc251879692bb1b943ef858d0b1219442d2879701da27823cbc79712b927867c48efe88971c341b689df21fa2df41d081bf073e0b9437284511db216944a187df0cb200dc12f825b012e183427d844b105e00cc281c8eb0a062212225c6590946112c3cb850312b91e5e3cb89508fbf02642c7825e8f2f1f5c3ef879703a618ec14b83251261257e37285bd12bd277e1768343073d084e2e682130ba527760b1816917351e962b580850e7e1cdc39392b90f49276e2b785ff0b990c4e22184450625183e302869d0b3113de1348f350ad60014000824b1cba42da279c4f30c1e13da4ecc26904da3652193c32712f125b64b68a1093af15bc200842920c223ac19a8e8293a3226474149cf8e7e40da4e6c6b1056a094c85e49cb8386466a4e3c475093126ae0cb81c08b5f054c4d585af168d2696941860513a116be4d289c7139e263c0af8153198a00fc0b580d9139616bc26c8d068b5f340c048873f0f0217d44e683c107c633e4677904d00ce41fc35983991a0a3cf41dc840f0ad214441fe91e10b5d273667787cd1399272e0a989ca93ab16f438d49d38732342a4e8d0791e61273e0a9816b19de054c4c79117139b130467f49cb879a34024e4c5ff2079271e0a98ce693871fcc3ac49c19cc615a43d2800d1cf526f689d8496936f09a474743b78cba196c1db49ab879e26960a98cfa93471a3482b499b8bce02824c7c15302da33f24bac6b10c0a166a4b8c2cd059206b24b6ca050de6283a44cc47307f60fbc92f489788e23c04248488585da0bd40fe413382661e92441cf911d4921fe1298fe890fb191c223486b87ee0fd434588eb0c86238a427c2552206238a409c6a50d6e23aa317c62f051d1e169508784901f1924160480d8cf63d5a403c2d70592090a3b3c4a521450d7e1af8f17030a1d9c3d6422786d606b2101c2030506089a3f7c31b069d1f36238910a8f97137c2698d348f9315a4208826f100a001400088691fd51d0611d87e50fde398c3a08e7b000202423d5c7ab22311b3610f86cc8f8f10ec25184828f7f1c2c37242718ce609c23dec2f5041208f23d9c0cf0f651eee22983be8f67013c15a844301f51ebe1fc8f9b1fb51e9e038852707751e6613590c48e2b095488f4713a3b60242382c9a321e91b362ef90ec800f09b42fa87e50fde001c3e3879117721be414846c58ad61eca33acae50121194e35286328c9b10943008f828c4b1c0c81d461d85f219a22a2c36d0fc1145615a804f2325121e3208a6e881b11ec25743458e0e0d141cf42f38c860bca088c11120ed0ff63208ea887b310d44fc43c3810a15b420a87cc86c309bc020880486b71b5c1ec429f80723c6439d82959f52049e06391c8814b109c0cb8f5a814309b420e90e8806f2b740508219006e176451e85790c12181c8e780a5052a44b40934295879e290c5198a2d04da0f0c94740a584722be43768625016a02dc5288a3d052a2af4326873f0e6e12dc723878123e2139453340a1806e17640508abd053e2b7451e85790c121bb41b08af90c4a02d451e82d305a20a5414083fd14ce001e20785690fca1f1c32987ef0f22398c1368bb91cf602941488c5306b6001c250805d0cea1e9a1feca3d052a47bc8f884eb081a0ff4243900f0e7e1cdc72387810e4e139453090f514c5139620785690ca6398c1368bb91cf602941488c530ce20d6c00384a100ba1e9a243ca3d0af20a6c523826d1496493c12e89ec881b01248c643c3947a4024518436389c21f7c3e484f486c349ac56e432b9472087c54d4307870a0a4214fc29f15b90b9e08d80bc853f189401b8a3d0af218242ec80a1157a0a7c83e82e7152249aa173c625147a15e453f8a7b0ad20b9c2bf857d0d1a13ac4fd825f016e1394517821f14ed0b9e312926314ea1f943f78e630e82417c52480b7145e378c0598a5e853f29f417383070c4a0a7c5488a17147a18941b0832b0d1a47c43f78741099a297481b8aa486c32a6410f8a3486570a7414d8399069d0c1e51e862b0c3a15e418e86c5053e27ec13082e780962baa14fc04f15d5028601b829d05360a7c1738ac91586189451e83071b5e41f41cc8ac5069e0d2c346870f23e21f943f78e631d0e1d04050825115562a5c6e680b314c902865618625149a354453c897302b62a0c5408a91151a226c5328a3302f202845634307860e0a7a173c29f05ce2b72190caf904d62ab2173ca3d006e0c1c173856b0ad22aea183c29d05360c844b883c3060e0c9c194896c860f0a7414d89cd066225ba173c29d05ce0c1c4eb871513b10c1e1738307081a0cac1b1836113be1c344f5440d8e261c3c4ef436385ce1894183848706560d8a1c5cf6b05190d8e37680370bb2277c43f838b13d20e6438688070ce6))) (q (q (ReplayFast.packedGroup 6 0x243a139c41b08ce38a2050c5df014209b40008e8c848f19e431e87030d7d08ce1b48207837e3de2101cc7d030a2e5c0b78bce836745cc017811e830b061464f89dd17d5061663e8bc680c7022c031918e82ef11f4213918882eb02ac13c417383ce4302098c63f206102a617584e1040a074c31d82970f2a1e6c3ee87d10ef21f5c28b84f1040615a420a827322be15fa02ac70d030a1514251836d057a0db438687df13be112c0d980f701b2061434186e50b7a43c42a284a3012e06c4054894305320d1c18e8951046605cc4108937127e24ec40e848906ba19540ba8131040e0aa43ca879d0f5201543b18eb502ee091c01c901f1e91081e174893d1e3e24d20bad11902ea1d8c3d641738366036438681850a8a128c04b81b112860db43ef844b068e0c740978207011a05cc3b087a904e2256a119c0370cb20db42258097072a06141f7870d0a8a128c34186e50b7a146405490f106be11f44a18233025e117c103440b8816017c50a445f84ae094405b8b4d16862d145a48b4109522d2a119c0370cb20db42258097072a06141f7870d0a8a128c34186e50b7a146405490f106be0d1c1f38f8d0fbe24fc244820704ae094405b8b5716f62d9459c8b8902562d72103c36d0e1a1f7c05481850a8a128c34186e50b7a06cc01b86590896025c1ca90f106be277c83580bb01e6117c8c3802f05c6085c11981a483670db42258097072a06143868545094602a41a383e71f1a11f44a187df040e02dc23281b3127a2cac49c41b3825e06cc244895a88cb1c340c2854509460db415ec7df1259081e01b865906da112c04b8395030a0fbc386854509461a0c37285bd0a3202a4878835f068e0f9c7c6847d08ca250c3ef85d906fa02ec12b8251040e24b409782bd093632440ab8d9e8937126c0ab8c89196a325c60d812b1959126e6e38c611cee38ba15ec12f0b760af42e0849b1712360c6e7852118dd126e20583a909360f143a28b391d9a2d922e0c157078a2cfa15ec2bd02ae0f1459d45bb8b7610442e089b1191e055c6cd45c19b8a055c64a45bb9832055c62d45199f660efa103c2070a322d2466a8ce918423374290c21f00a6104487545198a320f145a145198a4214641e28b408a430f145a24519881612a45a68c2900b2087c87544a982560f14599420799ae33ac6898d09184604ac66f41a5962e25620c2c1851daa12b20c2c70d0896025c1b689df06720d1c4a180a9034a081c1ca818506be02ea231c029003203ca1afc70d06da196401b80690b824332103c257135218220c2c46306da1c344ef844b06720d1c4a180a9012e06940a287df016e0614859860d0b1e125c4178029003203cc58b881f025e06cc2448916836731e42d78bb6830b025c05b836d0896118c386894301521f7c1b6870d13be0c741a381b1072a06141ca834706da1c3441f81b30b1e17fc24b86e50da2255a0d9c659006e117c30485c1209a21440d982e30a4209720d9c1b30c521b74672845b092a461c86a41b38cb2114490b8632830b14cc32c861b0c6a185c22886e5093a16942de85c10bfe413425891611eca03fc0c281b3143614644dc41b3806e449c82e41858b761e5c1ae84a9040e0ba4411812f06be061430881b30ec9208e49e912712691e5e49b8519129d16ee4b0893b0a3319cc1afc12f06bd12a61ae82990caa081c3d0879688c70db438689df08960ce41a38943015206943ef84a90b7a170c2dd84630c2e114440c882f0b1e49f428c893080d301a405745198bfe26a432084951032101c417446386da1c344ef844b06720d1c4a180a9034a12a44d487df10a620b4494870d0b7a0db43ef892f08960d1c411870d0c1a282431485c30b4a250c1b687df063a3cdc2998299124e0d74103846305d224c478e892288c7195414b87950fba1e8428c80ff0762118c496485386da1c344ef844b06720d1c4a180a9034a12a44d485c10b76170c2de8659006e1b742588853086a18cc4aa85890b1e3f0c015882e92ab255412e49a9810e0264417495589f649f2429c0a909520db438689df08960ce41a38943034a1f7c24a882d103220bc04c840690a313ec12e482d8e1a163c2ff882f0c3a215a254c36d0e1a277c2258339068e250c05481a50fbe469c3728681103218242c783ff095224b2411c63b0c7226a481889ae8f2f1e5442944ad86da1c344ef844b06720d1c4a180a9034a43c43408954834b0db438687df0062007c07981a50dca185c1f9882c834b009c0a285c3161e208c40d83e5092e04bc41e882909123094670826919d9025e22581a504ae02a404b80990e1a18242dd85c3010e0db41d182f50fbe12b4076882f160a009c03e80be895b1c341b683a305f21f7c4ac422788c625620d2c36d0e1a0e8c16580a9018202f40d291a704f644d20d2c5c3160d02a622583390e1a0db40de83a3059a3c4c25680a9034a089c01884a7105e026405e40a9895a170c0de836d0e1a0e8c78982f5059a1f7c22583470672277c054879708a2129c255915510a202642c780c122c201f24aecef50b5e25745e44851905e125c018801f01e621444afc151194e35040a58cfc92bb052c5d847978b8216ec34186dd0f2e06a2256c1bd06da1c341d182f90fbe112c1a389df234e1b9425684a70c2e25723cbc1471f0e006c04c807d018112b63408683037a) (ReplayFast.packedGroup 6 0xcc43b185ff06ed09fe0998711050e21ca118c1330e2208c4439827f050f1bfc443427f8e2204cc11888731102195c438863d04fe21ec37b828711122af42d1427f8fae08c6099854304620a34457827f066222f213fc7110642230432c83f707da204c168803704fe17442a888bc86431bdc45d855911790a3611881330a861c441fb83ed051a14ec1c586570ab2204c2e98321157914ee2bc86590817158c409438b8ef214b4488428d8266150c19888e3047b14ec48c42318266150c38883ab046208f414685550a960cc445e82bd016202cc5e2838b06490cc61fb83e50ab2155c2cc43258a7e0cc442788c2857b0af419289d904de3612192cc3504d630f2146c7110a8604cc118823d075e009c1f683ab051a0a7460387d30cfe0b6c1b892a111d602bc05b863d0ef20c941c588df115e239c2ff8b9f057a16b446e4325875636bc6e98d891a663754621838908150a361188543026608f41f2801f01364a64388858d051a0c9438088d2851b1c446d78d89051a237c2fe8dd4851b1c441c48d33051a22ec13480b318850a3614388bd05fa39ca11ec2590b7508c62a1823d046e0a34118823907ea009c1f68031017602bc15786c701810a361f2801f051908f62a181330e220f9400f823d051b095404d423d846e08c411c85010af20fdc1f2823d051a16721d3c38b1b5e0e24699438b870a0e1c696428d804e0fb42b180bb015e03046208abf159a0e14192423d846e08c411c80370176009c1f683ab015e03046208ad914760f1457041338a860fdc1fa83e5075a1d8417a823d0aaa04cc1cf91b107420b6c168836d06ce17dc3458eeb051a08e446880ba851b096405b92a08267150c3b0823d0aaa0df438883f5074e00c41d582530672051c1c58d6b1ae2359c66987bd010a152c6bd85e704d615b420a828d115a211c0998788871700c42a18761047a155419c83f5028e094c17a802707da0eac1c58db31b0a339c0e287bd0a9636fc40e8c3d0bee3bb4057481d882a15b402f826f1c8a22b409788468f7b0bd41b482090f7a08321c5c0310a861d8411e855506720fd40a3825704a61c441c58bdb19b620741c7881f04121ef613c80b50f79207e1d58d8b0bee30d402f854b133636522a5c3f707ca0fb42ff85d10a96166240ec2f5004e0fb469383a3041a05341b58841015e05ec61a438b903e150c3b0823d0aaa0ce412b82f506fa1c441fb83f507ca0eb401383ed103a0e8c10682d106da0dac34580af1dd616642ec85ff071520761fb83e5103a17fc2cc85570f3920761c7855504ae0df41fb83e51f4e17dc40e838b0bb216642ab88bc87170e2c5fe89b718a90e2e87a826b0715207e2a18761047a155412b825305ea1c441f6865b05b60b7c32c8abf0746276c57d85e7153a2abc13d8a550bee26dc534455587ee0f942cf8555073908f63b082f50a8608f41cf83470b7722941fb83e50ab2155c2ce423d804e0fb41b4836d06d602bc40f823d0b76416a11ec2d105b6204c17a82d706da0e841b4802706d60fb4057881f104208f405b825890430fdc1f2859d0aae229240fc3af075617fc2c68b9f113e22a444685ad05791f5e2c6886e8ec3220417c8b2b10e9170e2e1860a8bef009c1f681bd015d150e29485359bf20eac91a437786ee3e9a296c58d11490b2e1658e9c8a5314b429a85290a7b150c47f45298a5214b440f45358a5a14d42998909075e0eac105c20b110114b629983af075614f429682cb0cdd14f629485350a7a163444f453d8a6614d4388890b0a7a24343798b1711b914f629a890b0a520fdc1f2853b11ba04c402a85a08a771bfc38845298e2214ec38885330a5214d41d783ab120e082c29682d305960b5c3eb8bd10ec2237c1cf88130f3914d638885350a7717e42fb8db48a6b14f429a853b122114a61fb83ed20c214a229dc5330fae208417c88df0a7621ca29ac53d0a660fdc1f292bd0a7a1d8429a89108ec30df43b0871090430bf43eb47618a660eb4488876311fe17e43bc8593157a2afc3b045e18cb2168e33c88ea8a7b14f42d185378a6e23fa2d1d1270bc214f62c488210a66168c29e888090432e0c40fc5891149207613582bc8b470ebc019801f0b461f7631f850a8bc314dc29e88788a530eac1d7852915b22bcc57d85130bc2241a3ebc3f707ca3bbc334863f0b311f463888ed1220619e43bc40f181e237d426f8d408ec71d8c48847ad87822daa3cec9190df624423cdd08724822daa3cbd087168d1e56488877991c61bdc48e47658eca1bdc37e891e8ecb245437989128ec7238c37e89188ec333c433c90b48e230eac30ec61d1be51c3620b84f68cab0c1409c46358dba42d230ec3c11bfd184627b8d96864b233c426853f064a4adc461433187ea00c44268331110623922e0c65b05b60b7c32c8f3a8b770fdc1f28501251114fe42688cf065223920f8c427011211ec96141e183c207c401a431f93320c7c196899c8a4325e4916897c8a2f022c23b926e89e3063c1c644a981ee471c07944a3809e0ad41298bca89372e0c2d1446588ba24147b24203931e3be46534185840606140b2816902c22e8a22fc7110c39112e23c90b486bf11ec85a42a980921404154905905d70f4c5b642998532283215ecdbf13b23152154c0490a024b2a14cc6f514210a5e4ff89bf051227f205cc0b90a7e)) (q (ReplayFast.packedGroup 6 0x156091809701e205241d0802707da06ec057836b07462294167803707ee0fd4019801f06720d1c02a868b0a0609720ddc1230179052609182f9041a03c42a680970eee06ec304412381e2048c0a4854d05f2025c1fb83f507ca0fb40de8055096a18242eb91b1068e125c6724149837e209a091c123114904ce1f2801f0135048e0948097024602cc12f4123812e182409481230d8606f40df805515a2096c04b860901e20eb41d5813305b2089a099c2cb07ee00cc00f83ed073e09e47df88848247048c38841298e220d1c091c055051103c604b85eb0c1a20dc58f891081b3080c09440a981e6113204bc7110a52025c6fc80a915de2bcc40983f507ca125c2698e02815314a404b80a901b20da43ef83f5003e00c41d08ddb236206f417c82ed01e6050c6548d0102aa216206cc0d90a52025c6a2871109be37e206cc529012e02a411e81330432007c01385f7037e01f45b980bb1f164a4a04bc0d90bfe025c13e8097024603642ff827e812f0524138812301521c441d783ad012e0ce41ce84ff1d7e0a2204bc149015209c406c812305020a1438881330432007c01382891e360bdc04b80f100fa400c06042858e220a14144c9190de22472142c5f707ea00b425683528503052409180a90686229213fc2bd11790526054827101b200dc142814907ee0fd41d682db06da0d9c3458eea829309fc06c82850b1202a416585ff0502052213fc0d901520b2c1d085ff04fd0a16099821901b217fc1d783ab01520b2c29881230ac109fe8d785f684e3048c06c85ff006e02a40998219075e0eac2c68585064244444478a9d10260b2c2988560824703642ff80370152195c17c81230b1a204c1d091b10bee052615e888c824702a438883f507ca048c90e80f0824702a417c81330432007c01980d9006e195c09188eb242a190c09885ff07ea00c4138839f23620dac1b385f702920af445a88ab069222b2138c0d9024602a41f285ff07ea0fb41c7921d0f7e06f425a8ce482470364054813107ee0f942d083f504e20ce402a868a81b302a41fb83e501b2166427f8953024509c617c83f707ea43f458d839e82470364091422b81e6257442c41238f3a1c4206cc0d9114a0fdc1f280d90b3a04cc10c8321015208f400f802707da0eac17c87fd11460a14091888d1dd246c43ef807d05f9048e05482f90cae08f40998711050a179c4468af9102646c206cc0a9224202a41a382cb026608642c990210a5215e41fb83e5075e00b41f683ab0aba048c2988ff906d246c44ef82c705ca280c46588ff075a074c31d84f30fb61ca415580d9213e23ba091c13301520d1c11e83af07560db4726839f05ee20a41428836815302a4471828d04fe0c94129831d015204cc29485790756195c14480370b1a16242a688e511b6237410284e1045618dc27788c30faa0cf443587a9119e213413888670246235a115c3ab05d218e40e98d711ae60f1411542898cae09fc2bc840b01520a22146c27f064a094c05481330a521c445798aef1aee204c19588c303a6236c2c4828d0ec50cae054872b11c50c96054889484ff02a413f8894864300cc00f8b1284ff09fc054832084ff0c9409982190066007c769813304321c441fb83e50066007c19581fd04fe162495e876286570964192c23d015204cc12a832511be0a14457832b11860a241fa80310b2617547c888db119e0d260e992a886571c441fb83af005a0fb414d91030ec61de42c987d10cb23d4a192c0a902660c9419588c28663375492d8cfa864b162446d858d04aa074c1928d6e865702a442743219ed2238a144c8e50e221bec46f4287878236ca054c0a9047b0eac118cdb301f30f046da40a981f21c4405486ff0df2247a054c133051203e438880a90dfe244a054c6c9046204cc1448711070a03e4294823d0a9a154c37f890b120602a47b488cc84631c44099828301f20df41188287117a170c3b142df8dfe2462143c2310e2214a41c28ddb02660a0c07c8287051b0fdc1f283af0b3e166412987dc850f22cc2e188b0846314a438883851bb604cc07c8765051a1cac11886f3116623d2118c8a7119a162412992a5120503e6294871101f22bcc5778dbb10260e146ed40f982661c4407c82310536192414382df11d619e41be838a85bf2afc1c28acc850f0a6c1be821907da0d24409865b05b60b7c32c8abf13b609ec216423181f204cc143823085fb0bf44098abf1476087c54e42878af2102c10c865b1f0908c6099821904fe03e438883f707ca0ebc01683ed04620c8456682871b5e280c1c48d330656046c22488ee8657007c013807c864304cc10c827f0e220fdc1f283af005a0fb41c28abf1ad6280c1d6832110fa007c01880fa864311241958c9281f304cc10c871107ee0f941d7801f075a00b41f680310cae18f47398f6917520b1c13f88131406111c07c8321070a324c6b5832b854a2312190c219003e009c03e828685fb0cac55e42879b5e2d9c10f8d6e84ff00cc00f850103f908c655e8385159504ce13f81331ce62ea417e8824826709fc1188543075e0eac1438133208a39342ad41338e2204cc3bc89110a5a09fa143c27f02661c442c2879504fe150c2bc83ad0cb219e42b18eea84ff04cc2a1827f0662238c388854304fe0cc4143828d923a1bcc48c4287846209fc2a187110266) (ReplayFast.packedGroup 6 0x14d402a865f0059025e1d58033879a0cda016c6570062074c02a83ad075623ac01686d508b623a2016c3ed03a6195c475805507ee0fd438e868b05f2025c3368227013600cc01683210ffe173411985490672048a04dc05507ca0eb427c8339040d00b602a871d05f219b411381bf065601ec1fb83f503a6195c475868b006600b42a481230672026a016c3af0abe082c286802d04650c861d5923d1be100b619c802c844f043c418420b864a22ec1928321118100c61d581d300622b641e08ae083a70eac93a8adc8063015401881d311d61a7c1fa83e5092d074e195803100aa0fdc323864b0c823d1c10585350aca01ec019838b107900ce1d590f680630fdc1f283ad0756089c1a484470b3219040188033165237ba019c341123100c61d684470c820f941fb8227069216641a18033003e00c40fe89e50aca35dc70881d311fd00c61d684470892007c018807b1efd0e460dc8838871720dc2bd8834841308242e84387859a3eb2167c2cf05b60e7a16fc50105bd0cee4a38dd481370fdc1d783ed075608cc7bc85d3240900b601680270062026c89b420b875e0eac299853d04160cea1bbc3f507da043c2574349875a46aa1a3c6490c650d1633c863d1d4d0c961a2832512290d162d585ad120d0d0e1d6864f088d074e1a181d3119215ec4664343910e15ec43d4341922215ec47f433f867e09b41358c38867f30fc1378d86867b0b3416e8242821f0fd41d683ed0756116c7b2810f09690cee29b8908866f0f1c6f34123914e048c451432b87561e6a192c5a912190c862d388b685fb00ec8d442e987f22e620a8c2d502a1025e1b6809685bf15cc30742ab86da0d12146c3a907850a2620288d0850b019c95142818dee28aa138c2ff1d59040e0818c72848f012c635406b84ea01aa038c07121e508f631e845e845710ec3b3420d88421e9a101d1f724b102160428e2482a30b348fe414b84724752099c3e91fc904a60a5868481b3060c66240a986ce0bb419b839e81370cdc1c8409787ee0fd416d83671075015609980d9048e025c11e8055089223d202ac711012e0154379883d0266025c138405582660154415848711a9025e123822b01b204cc32b80a900aa025c38883f507ca0ebc019801f075a00c431e8151041a23ac353867f028e09fc04d8129161a080c84441298252239c37a88de841b00dc094820c84ff09fc2d78be902aa2ec213fcc9d18ea05645ce4151875a04cc31e8247089e015446a82470e221be40a84247845604cc00f8031048d03661158133003e00c406c824781f6121c07940d980aa091c06c88e50266025c38883af075a08f4349834f1d7e190446a42478266025c1fa83e50c7a19e42f086bd058e482206cc133012e1c441fa83e5003e00c41158247090e126407d827f0dfa03642db88ec84ff04cc1238271890e23ca123c83d026608ac00f803101e608f404b87110dfa03642db8836847b0fd41f283ad0932190422640d98e221a44054832f012e329c4dd80d91a820e2475c422b9ed204ce02a88e30e2204cc16f42278c8e0eb4223420d806e2bd446f85f315790546054809707ea0f9400f8031175e1b0c0a888f501b2188c04d8341028e257a06cc0a9012e0fd401880d9028e399c33540d987ca036487180b70166089c1068e0502ae340a113cd8f02ae336a106c3ab041a37a46ba8db702563132106c3ab02ae1e5a0a8c0970d8602a41f283ab194632ac653820d01b2054487180b3191a321c649812b182d083604b86c301520fd41f2801f0062051c18583410136188c733903b115104ce02a87110266238a0ddc6490cfe0cfc35f41338266196433c81bb006e23ac32388ee84070ebc31f85530a0d04a6380812883771c0448841338df22472094c6f9122903c61c38dae8153015404b8711109a02a442c86ff0df22174430863d0cf21af2054c85900aa213405480970e220ebc1d686570e021be442a8861006e1a9c12340a987ea0f9400f83ad0062126442c84871ed219040544055841a03c402a801f006206fc07981291ed22442094c20301e2083400f8031037e03cc17681291dca3da41018055012e1c4412f82988253015404b87110266277c0dd8128841b080c04b83f507ca0eb410686c30926191c226420d8e2201543ce822b11da1c4402a879d05f2080c04b83f707da43f48d885d30251080e0788055012e1c441fa83e5041a089c1a18347040606fc3ce84970456206c4798eb9091217cc702422b87ea19041f94227844e03c400f8031045606fc079422b82660fd41f2803104560cec0a3884501b2124c4528487104d08ae10687110df6229a113cf69114908360788055037e20da101c711003e00c407980fb090e1e720ddc3f707da05261b49212825304a42f885db1bf904a66fd85e51c2d048e2bd889c81e3015404b871107ea007c01883a101e20d0c19c8347028e048c1d182f905ee21640798129106e17cc6a38d03029632aa094cd2d19ce052c649412387ee009c1f6836906da0dac2e980af057a22ec46086ef117d03c602a80970e220fdc1d7802707da0eac07883a305ae0da41b6836b0ba602bc15e85311176230445b85a71b7e17cc70b40f185f2229202ac3e5003e015404d81230742052409440558292048c1fa801f00620e8402a820d05ee0bb40788339028e08aa078c1491149))))) (q (q (q (ReplayFast.packedGroup 6 0x52c2e386b50d46482c7c840f98dde1a2407c868504521b0c31d46f18b5e056463b46c3878215bc28085c70d863752377c0f90d120f046b98c4b00820b6c6c646c3989633ec6c681591e111a2634480b50d091a2604680bd0d0a08a420083c10ade02241d7868907da13f469f8df7099637fa344c3c10d0a08a404692370af2158c15f467b9ece0afa27ec40107fe11d4283860109fa14144eb452d84b23d7a22fc3c10ce90b861828a0085b73d340484229878236d431d864d0106117c361852c8297196c17082db0cae2a8c0a582288a5b0f0437786891e1205c433d8d731baa08e429646c388be1b0c34446ef8782312a361d0370e6e398c1e08ecd18951afe0cc87f08d130f046c6445f816a19341e0845e8c9b0f046fa4083878237d41e080831b69150e1e48b5a81070f0432680830a8605b47848d8c8c9b1934342c3c1247d19ee2808d728c9b0f0462583c1016a117e2688d3e81070f040418df487bf14a422f408381060f041ef867f0c9a19d61e48b628c9b18ec33d83e10782490c6c6804300be0f0439690ef16d90f7e041863b07821a7c1f080450a8619349338dd519f636d46b983df1b19193620283c1016e0fdc342454387823292041c3c11bea193434486750cf60f041d4924300862db467d8db500b2020c063821f0a861cbc03a45438a86363235ec0b118951a7e1e08bf28d130f0433a867f0d1202cc349c3c9166d1a2620283f707821a166fb84bf1a7d19fe1e092488cf70f0492546758782312c1e080b117e5193631d83c107c22fca325c05f07823e8c8b68d0e8c87301c7fc45518aa242da31dc3c1246d18e604580cd006918be94385d0842b0f0c10a86c08447088c5c0822316c608845aa443f887e035a225c3f708a2067494f80230281088e9498dcb044635b20f8c3ff03e2112a311c2531d29188627b8b588c1f27242304531856a279a153c3f9054d026e04d85308bef1ce43be86748bdb0e3c0e045eb997605b477145e190fe0ad408d91648bb73da45d480248af7046c2bd45d78f6644fc92e918a8bab1aec12982b506a60d541b3831a8b8f094c90d45a784a6169a283c4010c02141a2e1c4431ee516ee83286a9090d15ce00d90708a6f15cc29b45ad8ada44022d5c305112116a63178bda8b4f180484e45a388ea0e422bdc3210f6e33d40c98f648ac31a7438c455b83362c1a2acc3031d95155e2b7864c8aab38dc56742a780be398c3e182a70145154e23b8e4a8aa31d2c134921e8a971b842e9453f8dae2de21adc52906b50f7e02183a900be13cc1ef853e8a9313541a045438086406229fc155018e020c0e283050e4a1d6c665453d9d9a07147ca453b8d5e34dc4d24529884a14a229bc47b072114d621392468a5b094c80e452988f615dc1c8450d84a625d2070c00501c1113e1348bda857f10a4200856f0bfe0ffc83082bf20f2113a279c4f31d9904e6217877d0271141e2b78f44890715bc2ff823308524182078c48301e23702281c403010e13e62388427072113ce13486210e8913be0668fe3075912b621290631e85129e1358fea8913006c7ff4487884a0f0c22f448387061fd222fc42520c239fc1c8445ba1ea2d62123c247152a0bc4891444f8d761662153c263054d07862e980ab2349007e00f81e080c7007c03141f1803e07c2216c01f1019102e00f8e508223007c08843ff803e3a0a1dac01f07690fde00f8f9887eb007c55343f3803e3f2a1f6c01f22b10f9600f8f6e87b7007c2e340ef803e03ba1e2c01f21510f0e00f867a875f007c81c43ad803e3f421d5c01f1cf90e7600f8e3a83df007c0f74391803e0ffa0f4c01f03d100d600f8034869315ac8c18d4f0691025e25380968717094c8504377a05a3e4215fc01f0bfe10047418899057d02b600f90e5015a3d521a4c5ed1cad0d0e134813c84933c04249413d860a11bc0c18f810e8a10bc3be824902790d061e08d3c8493003c12443398e92354a18cc6890631061e1ed8186866f18147a3432b887e42d2119c01f0ade101474185ff0852021c55382331132146c5d58f47257e276a192c6b3112d01a67ec8068864311c473442bf84b240b2119c01f0ade10a4044840113a23d4a113c26f10d2373210ac61b090506b634e8f4a80ef045c03b410d84d6087c38241058c9e06aa072c43b087a3e2491540dfa23e021c23b804b803e03340258fd502863f8c0d68971020a04347bf82bf01e5000e072800301bd083e22c9004841709a46cb41d39ec202f2091c1530f524462087c5511e15026e00f820f042a00d204bc01f0fc24a44228406580ca085a02ac9d50e4100b61cc8720803f025c00f40278362030200fc3ab004e007c91d8dea803f131400f402786ee00b402a8709075a0eac47b908d1071007e00f83c103a5007e04d832b016a02dc02a8123005a007c1d68027075637b46d98c4917e2181430185b71be2028410c807d06ee423408741d38246026c6fc83f507da01547a1802d006e0ddc38486d511de23ac32581d3072212c20e9c02d00aa1c243018dfd0c0a16dc6da83af075a0eac7b282dd0a620cac2b080b7016a08645f980a11895048e0918df7075a0eac22d802d00aa0fd41f284bb11ee37d43878496824713041d5910e821f1c2447b409b875634f4018c3c11a7d00b60188055005a23bc4748703021d00b601888ef012e) (q (ReplayFast.packedGroup 6 0x21c2028f8908fa11fc0e6844b85aa0b4c84541cd88960734108444b810e10147c4806d08961492360c6b70c65120625e8b708423021c2028f89084215bc66185ff0421073604384051f1211fc24084210ade17fc28f9061250a3bac0e68baa862b301c8898314839b1aa40e6913c8c5f15bc300876b1f55112e04384051f1211fc2409151084215bc66185ff0a3e3bac13b902d1756276c18a844b010e10147c486010ade164c35486c08423147c29282110c5d1c160d191510842149c2df80688a4b108428f89db077e1a0c3e343a781e20e9c6a544e98c5e0b7422e8bec839b108429284e9039a18ba360c42120c21204360913d0ed6149427487d30ba200bc05581408e070c0c27846f58dea14b629f852c8dfb083431746f581921bd405d46fba27a3e2237ac80b0aa51bce0368f5d0181154e29f80c916da1526926853f819200541e78b6b084214fc2bc8a3d0ade154c2ff851f13b63ba41e280210f810f162b785ff20c210041c883c520f2141a29fc0c90a7e0f3c5b7453f879a0f3c2a480c9097a10845b9851f16e2276c269853e8aa7032482c44ab89560efa2a4c0c9002a03661e78b6a8193036405886fb0aa61bcc06c808907ea032437a904d0a9233ec6fb8db51ae637e40a6817d0082088404a873f0e6e391c3ba8e5f22c63f1c6ff800f1c66141a2a9c6f50a92154a37dc54917e51bde0ad8cde8deb03642a480b51a7d1bce296854989b61522377d04d0d7915262a480d9079a413405a8d448d7b0f346dd454981b21af404480150dde0fd42a48de88ddf005435e844f06811af605a80d88cff13246dc444f899237aa170c37d23e5082e6a084bd1a850366227820b0a2e0b8404383f501b201149388dd51b6a37dc6258cfb0c9b0d0c6c6420b841603642a9c4d11be9082e06c820b1a7d0366227867f089e154c043904d04161af428b83f501b20f342648e0881b310446908d451a5a350c11085fb01b240341348d268aa71bbc22786bd0a2e41343268553079a34046bb8d9302f6053402080950e6e398c83682691b751bbe33f844e8d87011c31c46bd889e413430784d50c991a7e8d28c0707191a4e1e68e088d1341342fc464d889e413410585f9879a3512227c44f0a5b00546f3444f841610be26d834085c302f4105c0b704150afe6ea8c4b066236346da8dff1bea33ec13482e08417082c217904d00ce0afc296844f1ae6312c5f9864d1bf114f6110853c8a5b10bc15f8517041641342968dd51ae62fcc6fc8cfb1bfe36d402081590bf20e14110879301290afe1058c4b041610bc8268d7317e637e415f864d9bfe36d411085f90a7b26dc6c642bf841637d415f814b0a790afe1058c4b04160afc6fa84cf1bfd0afe1058dd517e635cc6fa903702e21cdc3268cfb0fb237dc2ab8263057e3632326cd170a7b12ec6fb420b841619fc217420b885e1934826820b222e142e1e684c11c11113e35d91170a2e141c300839920de1c74390850b09ce1b6483a83590381082e217864d0a2e4134227853d07ea471428782591ebe224495484d91c2a37041058a888a7b0f346bb8d011ac2382484c9036889f2f545fc8be917622f8c110844f17ee2f6c1fa91c50a79113e2fd84110306113c806467fa09a192a33acbed05c51936217904d099a183a325c3cd18a1183e1e68e028b57380c2698e148aa710bc8268543879a2fe2217c0151bce10bc00a8bf1189235c46d980410a8613046f54543880215bc1ce8cf91b1609a486391171ba514f612c850f0b5510be00a842f1bcd13fe12c859a885f00542668de8878f12f46f543a9802a0cee6f383cd1bd90ce6166845c866f0c14170c15d0ebe47943d842bf8082431c67d42479136308a119c40b05c508a620085528297180435889d2827b094c89940f98b2e0f0c76840c9880211dc1ff40a78092046c78890cb031a4252041cf690d29012e23782e0802b005405383e10c7500c60ae8bb4802b1a1400a863b0bfe020c2b780a7010e101481380b7006202c41fb8ffd0f3e012c240847f20c63bac5d5887d048d00c600a8083014e02dc813864d07820cec35e83c1006233ec02f8417078205ec1988338814f03e434f401587620f0405380f9002a03240a583c90279052e1e08692827b290451f823308c103261e08b93165e296415f8b08814f005420080f9078215bc34f8087016e0ebc0588c2d098a318a00ac40101f20f042b7801517ca021c1d786751b9202dc2628d2e802b03e4053868508020fdc1e08df70782032434f8015098a348a00ac0450782499c04e840107ee037c2b78015078e13146ab401588ee100400a86af066e126427f844d0c524a7406a8c70819311dc1e080b72506130c60640a78ade100407c80a70cfe021c1d783c1019203e420080a70cfe0f041d8813d1baa1aec12b860e827b0f0409e83430a8504f61e08cfa814f03e41e0869f016e01149388dd50296029c134813d098a33120a5c3c101f21a7c02292711baa15bc2008087075e02dc6878d550c9605ec0a787451b4210bc3be8654814f13146944015878200540218ca4802b017c04083c10752052c7fa8745045207141348015014e030c81242299a52132c6d4414b80be02041e083a902f205fc5b48d29018614f206cc17f01b103e61e0868504521bbc07c92630c7611dc0e884010ade17fc27d85010b32) (ReplayFast.packedGroup 6 0x8e2108023006e085c08f820d076e045408d822b817606e48be411f8046047c115858b0842180476883c3004203240278c9900520f4407a422b8046180408f80c905620aec10b8037251a10842b7822b00ce0afc2558815227615842e8854903821fc41cf45d18c0233922b0c0cd0d8d1526157819903260d64171863308a62fb2255c22b00ce0324027811f03cf079c03e446381d6255a205cdd5079a376a1e2c0f5005214a2121c42108a611e41df85bd097108ae05d915100da0224064811f0562085c0118037009e108411580eb0b96200c121422b8046047c11580c922a2013c07a8f510196201c10688f884574544036808901920ac401b8421003e032c0678fdd07724a5c22e411f8192013c10b822b0236488c2b784630046279c01781ff0b1e267c18c858d01ee12ac10c811f00ce18042ec84211e7a32642df85bd1fae0f141be840b039e3704149853f8f161ce40498bfe839f073c4d743c5878a0dec0cc85488957032402782170a4e08aa23dcdd509b2378208fc0c9045615bc29f811e86b311ec8cb4353884216f4255422b84560d4c115856f0192013c29f82170046180401b835903fa3a7c05d8037190209d408a81c086b3013c01781c91e5108ae10b822b032a02ea115c0c9021215bc027853f042e008c30080370456143c1ac81ff03fa163474f9127019200dc084822b0c020f1405d81970a93174401884c70fd50d6601790ac8457013c04580cd0b9627ba0cec19d253d085e10b80230c0233940d180bc842f10840608067057e008c11580c9056200dc10b8421017a074c0448fdd01960d6215fc65d2295085e06482b1006e02f410b822f0399085e05582b100ce00dc15f802f0196468c1718705042d0afe04482b1006e013c15f422b8a9208ac8be80bc8457152406080230456032402786010ac21d5c1b883a1017a01ec0d1908f13ce03dc7eb802f03fe16342e8c6f51d7908ae03380c9009e10840fc81fd0b1e00ac7c4822b077115860ce80bc8a9315bc064853f023e030229fc42122a217021cec69f073914b66fc8e09098e3852293c11b25290da61888314857f172c0e641dd842609e42e940ed81da3752032c7210da63d2a011c4210ade4184064928d00460a6c15d806506ea45f40ee80cd019e18cc36f85d304c60da43d18561057d102e20583cd0061102e5dd8d1b19e6056c6f242bf857e0f346dd8d011bb6380c6c983371c2907760648023084215bc205806700ca0dd48be804f03ba149605e811b00f907760ee81e7006a0fac2ce440b80ca15bc210837506a745f405d406580460a6c064804f084215bc83082b106a6102c032811b20b900c60188dd488170ac414d8fb30576013c0ee826703ce045c391859d07d6032c205853e80cb02f4064802305360d4c15884210ade4184292802f01960b8c7ee82670a4e0192292c0890192008c158829b084215bc830835886a7008c14d80c9056202ec210856f20c2032412180cb05c63f7429385d0848702241ac4209867a082412140238192013c01183530e32008c2b7842106ea03241a980670e210d4e0278421100e1522011c0c9084215bc830811f0182185419e83531baa013c9468aeb0a4a488c23189e701ee00c4011802f019e14b428781ff07361bd42cb8647078618ca30ac4210ade4184064804f231a07f42929164823f03cc1178235244a1854089c067009e044a079c04f231a07f401781c901e6047c7db4549802e07f400e852d0a910d4e064804f06a61c3c82c87198236279c01787188e4b0e4c8d8836d1ff11c6608d80f708c6488c03384210ade3ba464c8fd70da20f441da83150b321b841f385d321220da411183c59bc20f1437a470f884203241a982d905ae0b2438780670ade0dd4388d29f01790dd61bc83750ba51c3e027824303fa00bc934435386a603242bc8a3d084215bc830804f0a4a279c01780cb03fa099c82c439ba0c23c1c1cd8f2d0413395410443c58e1e0f1460a470f82e2056468e47098e420ecc6f086f5863e26521a9c0c90af228f4210856f20c2013c1a980c100ce099c089c0cb1efa045c084811286a715e451e84210ade4184064804f03fa00bc0e4804f06a6047c82c45538aa6300c0b78ba08aa705c40b58cb08a93279496540319a1a00c46014541a27a050a29fd14d022514b67eb83b8855316441548ed7078600ac0fb4327930a0c9c4bd4525841a0452225c6d70e3d0fd622c83b887a3191c8a643c582ba2f021bbc973135a15044d340ed81da2d9a1acc04f0b960d4e1718fb31efa0ee2140d1fb174e05bc60a42239442289c1408a2284230ddc2cd41cda2563ecc64c4183830a0eca076c3d11bb5032629686f5080a021c2b784211f1203b41fa8473019217fc28f89db1dd2112c1e240c98dea03b404384051f1211d42b790c90192409c12b86bb2436060c18d818305920d9c762835483070d4c1a882ed1d89032629f80c90dea03b411182410ade432404383f5080a3e246ea854916962dfc5b181cd166e060c5ad83191f3e26cc13489c51df60dd41ac8bec839b14fc6ea80c90a921bd4076856f21922d2c1118241010e10147c483191f3e25bc0a780b316a103b637a8087080a3e24210856f0aa617fc28f89db1dd207348b780ed1c79073637a8553010e10147c481cd0a4a01b410841cd8bfe10842b7851f1dd2))) (q (q (ReplayFast.packedGroup 6 0x6fc0dc81211cc211241bd81050632041e3f88ce4820b041c2b781050582186c40b91a508c903e605580d10046025c076806719322c7c2108f3d0b7a16fc10680c900f60afc0c280bd03a603e415783a11786073c6e08de11a3e36b49408d6481f300dc8ee817705e20bfc751810481db030405d81b90575025e06880230156032407680f9009201ec8c680970d722ea41bb85ab1c7e133c71640f981da10842b7906101a2008c05580c9251a030405d822b03721f4c640827505f6045458f814681db10842b7906101a2008c05580c90b320fac1f380ed009201ec71c820d01f206e47308b1f0fe2279429640f980f62c7c4f281831c2903b606880230156030405d81b9190209d417d8b1f042e27941d9817519410346055802301924a34210856f0c02418407680d10d521a747f080f90092019c03d918d03fa07e479e8c990c6600ac2cb80e481f3034434e86a9084215bc300906101924a3406080bb0b9e06e4044806d190218cc13a82fb03f2139c2cb871f133e172421d83be81a310842b7860120c203242cc83eb01f201240338e39041a326408380d081f3108406080bb037201b4640871d0e42172413883be81db081c0df876b0179034638e87210db23e92055c0d10046032405580ed0c02163407c8049046a203c0ff802f027e0e848ef81bd02821ae4492413f8ade0344076858b0b1a032405580f90092008c11a880f03fe00ac4cf80671932108479e8601006e04fc10a8705094a070405e413f81da034421080c9015603e411a80671e7a16fc15f822f006e477409f80bc81f3162c3008421018202ec74f808907fe07040cb818b042903b605580d10842032407c80ed046a05cc05e81430e4a0e7a0a1c0c90092008c11a822f084215bc83081430d72022c71c813f827e07020bac5eb174a05bc6084143819201240118235101e108479e80670ade05d42ce902d22ae0fac0a18ea503cd05d60648c991d92008c0ba8e8110ae07a20bac0c903b6165c64c808b07ee0ed20b9c0671932108479e80c9046a15bc1f683871caa116467240ed81a202ac07c8023084203242b78579018202ec403833d1d3e01b43e9817302ea158c10482ef01d905ce74f818b038103e605580d10046032494684210ade1aa434e80f90092019c11a880f1e7a32640b986b91d02066c05e856f08421a740648049062a019c64c822f0d52418494688191c7207a431984571e5a079e4fb840a833708d4210906107da0e1c31984571ca905ce210808b1c7205ca07cc0d1084215bc055802301924a342bc80c10176201c19e806d0fa603e40ba856304120bbc17a80ed93ee03b20bac0890b2e0bac0f440f994e605ca055c0d10842032405586010b1a162c0fc8ed10786006401581fa815703241db80aa812f4a34210808b02e6025c07c80fd0421025e04584210ade07e42b985971f22172c1e1831502820dd404b81750ba505ce2b790610d521a7489e8315241902ae05d80c101a210842b78173068a08f42e980ab038105ce210856f004603249469061070e1f4c08a81478d720ddc96541158316453c0a0847f0cfa0a841a38572820b022c01b928d0ade07e4328858f227a267a068c02301a20bcc082802301a20bcc0cd86010842047c0a381731e7a16f44b68de10502260a068c19b0c02176408f80670192008c0f380d10d7204541be81bd028e2df47678c991d020cb41b481e906120c9c75e436990be216a196c21906d1045601180d10d72047c0f380c90336180401b842100ce0afc18f8235045e04540e041cd9bc207340f48520839b216c424832d1095045615781cd022a066475e40d1823e079c064819b0c0200dc2108067057e0c7c11a822f1e7a32642df85bd027e0344783836702820e3437343699b82378414982810a7d04fe0c681cc81a30124068913b244e07fa068c08b006e108403382bf0b1e07a47c4813f01a20dec13341e7823e066c300802308420e840c281e71e7a16fc0e982af07250c7e1db80c883cf02f401b842100ce0afc06481e7046a08bc1bf92c11e79079e30080c903f2163c1fb8ce4833703242cd811f00ce01240f3811f033602d4064859b0092019c2b785991e560f9c1f58023028610fc0a3c0c9076e047a0a1c42100ce0afc024856f0312050c2b9826706ea0da40a241438842050c0a385cb1df6190a0cdc31f0b36047c03380c90092008c0c280bd03ce15bc1c383a10192012403385991e560f9c21082bf251a066c1e88393822a37543e58de0870f10841ba917c863f03242cd811f0092019c2b785991e560f9c1f58023063e0e1c1c9839b05e604160828956873706f4033842107360edc21fc1e91d0232621dbc067009201f21cdc18902860e6c2b94387863e032408f804900ce15bc2cc8f2b08420afc05e83870ed6099c03e431f80460c7c1798720863f008c08f831f01920124033856f0b323cac1f38421076e1ae41e8811508150f4660391130a1d0ede2108067057e062438e86d9180e099c2b98146863f166c03380c9009202f40f3856f0ed603242cd804900ce166479583e707d6108415f928d0336019c012908f1d0207a20cdc19b180e0c542e985cd0c2e02ac2a0857301a2478a0cdc145028e066c133857285d710fc1ff42bba0d2320210bcde105020ddc70a411fa0b20bac9654115863e26444cb83231325) (ReplayFast.packedGroup 6 0x126433582b503da3aa475b83bf1b8216fc449886d0506222a011c14903b9008630d82cd0566117400b83b88033032494684210ade008c129811f0092019c15f80190b4e455c067802100ae044c1d1836d06d60524073830904861b0202bc0c90092094c8ab842100ce0afc94680e50dc2039c07a863308a6015a07ac253056e1adc1a683710611039606480f5046a039207ac0c90092094c8ab8815027a3e2c2108067057e02f40d1814a819f032408f80490046094c00c91570b4e108403382bf251a17840108449022203d406780e508421b840cc80e70c66114c91040e78ade1a94186835881cb01241299157102a108403382bf0295033e15b86b70ca101be185818d0289008606480190046169c6724019823e033c00c81070192108403382bf0ade008409f81311e2a267a010d27707da02f200cc0c9023e1414067802304a641ec2bc80f90cd2041c00c838f0042158c2108067057e15bc0df813104ce267c0c9802900dd0086129842100ce0afc024856f241e06fc09884a3133e11240de80291f9a18d425a40198192094c05b928d0a0a012408a842100ce0afc2b7801903da08bc07280370b0a0084098834d216a1afc75f840d08b2187a072c0c90092108403382bf251a141408a8253016e00640ef81ed0ade167c35280e707f61afc18d834a8033094c83d856f241e04c44cf802b1d7604842c2801901c9048676180e581ca215a083c0c90046094c067907b19c903e658c80f5846a0ab41ca81210601033e08f80cf0192008c07a80f9020d052e1fa82e2820f032402480671e56108415f8587080a0f9c21080c90ade02f40f086dd216a114c5f68fd9096103e60648023023e0124033859104a608d4156819b06a903d602480671e560f9c1f58421057e052c35f80f916321b7485a845317da12c473081070326099c17183950601033e06485050356047c336856f0842161c0c281490092019c795859107d60afc07a83a30e2e033c36981c9216a0b8c22b828481eb032408f856f0842161c0c281490092019c79583eb037e03d20d5c1850192047c0338049046a066e17b807c830b032428281850cda161c2c8872119c906162c880c90046094c1568354830737fc0bac3cd1c2905ce2b790610b361adc32941478c66114c1dc414186ea1b8425c40218842114c23c84b1133e12bc0108352827f45440f8413188f20d7a089c2f502790446395878703f1041e15681e503ea08ca07cc58707ce10842b78213234a174c7498efa80330064015849b1b6103b64d687011341039634c80d3978216bc63d40cf8da61b6485a8fb3006a034c21e8674804703247c58022812f0f346c94023819e032408f804900461414946809703560394300858702620e8408a81bf0d72032494685050092161c08a85850b1218040338c9900fa3a04076840a81cb025c06480230a0a3a440648023019e047c04b856f0842052410380e50d72173c42b80f481cf108403382bf009238e401a832b1f110396024808b1c7203d204bc0cf023e019c06480490046025c0f6920100f9025e067811f019201240118505251a025c30085890b0e045435c80e503ee00ac7c4847b063227da072c421009218048a0928d0a0a161c08a858500ce077c79e8c990b7a3a0401a8eb70399025e0678421023e019c15f80c900461414072809709ce01ec0dc820d1932039c07c85cf055239848a9810681f30124282928d084215bc2ca8593022a1ae41e8870881cf112c38f86310db2398204bc11f019e008c064842100ce0afc2b780e70b9e03e418f823503de3cf464c80f5087a025c3738e81216a11f4188814481cf019c064804901cd03e604586b91085039e0f5807c81cb033c210811f00ce0afc0648049004614142b78185017a02241f683871e7a326407a84e700f6039c6fc85ab01924a3439085910d3a039485a40f58842019c15f804900fa32640ef811104cd033e067811f00ce0324024802301ea01dc77e40f5819e047c06480490046141407a860102820e8207ac0cf0842047c06480230a0a15bc0a48207009212a2067c0f9023e032401180670092079431c829b0562033c2c285870c0203242108067057e0124282928d0ade03d408d8ce50a92090c85a8447078903d62c386010842019c15f80c9017a07c467240cf8046032408f806701f215bc210804903ca18e41e881130b22033c76b83c30da2022401482e701e9033e0648023023e019c07c81ed0ade108415f829b0092079431c83d102261a7485a80cf006a02242924113856207cc14d8421057e15bc81e915307d60fcc06780cb216a0d6434586e70dbe19d207cc11f0192008c282811301f20324024814081f3032494685050842019c15f8587006e03e42c48601017a0ffc0f8831913ee3af2089c023023e03242828579027e42ec0d98113053a28f40a1c9f71ba9044e06481130842019c15f80490ade0b8c1c380bd0283046c254413f8842019c15f80c9009214140f185950952046c05e8f3d211e02241f681f1076904562108067057e022c71c80f8820b006c8bf40f981161bea076c327180e143c1b3896d039903462a98dd481571b9c64c409786ea3a62011c023019202ac04b80ed00f603442c681f905e2203a068c0ab01a2008c04b80ed00ce326458f84211e7a16f42df820d019201ec15f803701f2)) (q (ReplayFast.packedGroup 6 0x1a5448d811b009214bc033846323ad015e672802500d200ae05d8049023633d400b86b50d46195c7bd90b50c6646840878f690055009600b8ce50d76100405d80151dc2015c012807900ca477c0de8f0722d6246c16c829903d2259c06b8439092500966728057002e02ec00a8ee100d606fc76e82990b260092035cce500ae01a600a80171dc201967f880650df228a2032cff1143d015e00b86bb01760bcc01582391d9100ae32b80bb0092005c00a80650a0202e40fe85830056072c02b8f5280cb1ad43334057885600665d49294802f005c2808ce50802406a00bcf8b19ca100400b8019059e125c011c40107f211d423990b50b3100660c18ce5002a006411188e10cb21b8c31486170c4e0f942158401002a088c95a85990dd20b5c77380bb00ce09141de401980322c640114019802a006405d402380ae118200ccb1900321e1c395804900ce07f41d286670cde0efc30d833880330f8c1f8401784a6454c6728401092d005603480c9003213ec01180890ade17fc00b8579002a02ac06780650d52121c36b842903c101a600a80170032032428085ff09f615e40558023019e019403485a70dae18ba034c6d7011215bc0cb87fb234a16ea032c0cf0032008c00b8579002a02ac2ff856f0852418409880c9011213ec1f080e501a601941d080f100d203b403584db1c4503b60cf839c80d715bc3ab897d01da165c31e83de80d315bc00c85ff019214042cc8023002e15e400a80ab01a60f8406780c104721a5411c842903c2040c830806b09f63da407a82ff0abe393403440f584720092072c56f003217fc01180cf0206005c2bc8015015610a483080c900d613ec280811504a605cc07283e701e9040e21482770a9503d60d0921681cb140417182010279034e01180b501a5033e01180190bfe15bc21480170af20054055906102620392011c01901920f8482d80190bfe0324280856f004610042cc80cf22421a52011c0190bfe15bc07a8425019e05240648015002e15e405580230dae040c87e839f05ea1a52081c6d70bfe15bc2129061029213ec280811504a60e2c089817307ce040c1d181f9040211540c984b0828308e434a413f8d0e0f42098c4830cf5048693185d682232c6408841158a02188a083c57706b1040e17682aa81f3177c27240e79a6e3e5a040c0811381033e064801901a6033c28085ff0472159406480190a0215bc2ff84010b32141c07340cf803203242ff80d3047215bc06780f5084a1b5c0ee844b0aae109406480190a0217fc81084fb0af2005400b80ab0cbe03e434e8e7f255d03e600c85ff1a1503d600a801701cb379c1e38de8819f032400c85010bfe034c11c85650032032428085ff01a608e4810804907c215e400a8017015615bc07280cf068a16641f38f6903fa072401280bd1cc21afc67240cf819200640698501019e039e11c85da819f032400b80190a0217fc2b7859907c607740678ce481cb14042ff825301720e2a069c015002e494a067c2c905b210941f3814107aa20fa05ccf691ce608dc0fc40ab947a2c02032c3411a99015e3958787163e0092010c57313cd00661d48017819215bc2108019198617fc28f8ee90042005c169880b04f1005e210851f13b619e42ff856f1dd24184280928d00ae054436b82010aba3da431e80170f7618ca02bc5ff084215bc28f8ee913b641842808cc3251a40ec3128707237e019411b820108ae1462010c5790ac600642ff856f01921404210851f13b63ba483083e1209a4a3401081510dae1b74100855d1ed2005c1df84530cc601ac05d4021803217fc2b780c90a0216641f590a10842147c4ed8ee920c24a3401086d30dfa00a628f842100da01ac1df86e703d21574332865f05c6115c31940218842147c77484510c52185c27484210a3e3ba4036806b077e422c37382cd03d22ad200cc5790ac61084010811f00ce0afc00c80290d461ad4064928d028d00a600c84011f1a0086064811f0092006428b857900420b5416882d3147a2af41f68e3916162a2c53684d7035e09e443240218842047c03382bf0192006494680210d6a1a8c19a863300ce100493984928043008400c80c90052015c27e8f5f04aa02f202bc421023e019c15f80c900321004946856f0742171c88d8505066a0ffc05e40298842047c03382bf01920064200928d0052141c2828335092d00a600c8401092e15bc00c80c908ea108408f8067057e11cc85a80210a2e171c2a2928d066a02dc24a88b3088a00a40678dfe805309fc0e740218042022404380bd0842047c03382bf003202ac35a80c9251a1a8c3198021005600a402b8049017216142c681ff03f60bbc2e1880e8173006405580c900ae0084357908501a63b0c05c8e1481a7006406486af210a039428b8ea50b263b0c6e088a101a62242072cec31bc1034e95585fb066102ae01080190802218a010c0c9023e108403382bf003210042b7928d1406267c23a8473216a141c2d0833500ae145c01080ab03d10086200847500ce0afc23990b50b420c6414480210816034c00f81030911034e32884450dea0394069815902aa2e9a072c4d90de2130c602402188ea019c15f8473216a008433740cf8982383a02bc421023e019c15f80c900321004946856f04a6171c35d907b11e2141419a926f08424504033835106aa) (ReplayFast.packedGroup 6 0x79c6ea810b18960e6405a819b0b5e017c359871d0d92329408d81c102f2054420e8bb90f02414202fce3100be3872085ce6708fa063c0858113035e12c20cdc3990126066c02f81bd1c6205e423881af20fe070488684b083cf079c0ac816b19f6226c65241e7816a024c39b8e6303d1066e39b8e630e7e1e0472381e6829702d40a5819b03d605b40ad82471835066e1cc81eb02da056c0cd8d1500be34220cdc4f111360c0c0cd41eb816a07ac2ef815083d709f40a8833f131907a66fe81cd1bcd079e7108aff160603c20a5c0b51baa05c40a58092826337ec09880cf03ce0e6468586b31be9079e05a8c4b1baa033c68b81e70e7e417c67d41e78e4e033c68b81e68283011c2bd4131819e02d4098904d02820e64685868d1bf6312c6fc85ef01cb03946c64141819e04c482680671a2e1b5c25684251baa050458a8d13193211641068f2d04be04fc6d29049060a0a5a0a0c0b51896375434b8485019e345c0188131209a024c39e8e85028211a424541e79b1a0cc4623414199be34442f780e48263345c05a813118ce387c689815b028104c668b81310732342c34681e503c63424234815b012632e439e41e5816a312a0f1cd170e1a1bdc0f14131890a345c05a8dd50062079462c8d0901261cfc39381311b3209a475041e59baa121468b8031084a02d40f18c2308d2097c09f8c39060a280460d811b1289078e36b8417037a024c0bc8737054e1ab202fc26d0ad2177c02f8be121721d143648f2513461c720f0c26d0bbe1d143a58f251c8e415c0efc32f0521074e63381831b49052e0a581519c823884634870d1b4d052e39b8e630e7e12dc90c8c6717c2387a089ce2f1b8e387463084170225033e05b81d3019e03242bc814b147a05445ff8a5513490546067814b02a22fda0e9c0cf0a86052e5f980cf816a03242bc81d3147a052c0678dc10a761af20a5c0cf029636e2067c0c9019e077c6278e0d030636420efc4c103a702d40648db503a6312c0edcd8d030709b420e856d0bee20143a2818283a7033c6fe41cf82e62c8a0e6cdb517c2312a0ded001012506ce19f8e6e8193032426080291b6906be1f183ef221506961e78b608297052c25e8db6829712ec6e34029819200a42608dfa828f17a42fd8e17209a3842014c147005206bc06483cf09922d3a0a3c0c9005206ca08ec403217d00a60de8147005206bc0648dff0166312c0d2814b18962db40d28cfb023a1d1c3988053223635cc0d5c03d21dd052e67d864d1ba900a60de8028827b391c3c08e6301e100a60d780c9028e37fc060814b16da2fcc7a4873f0f021cdc56e8ae10356073467d81cf0d660e6438e86c91b1a15ac2098de7005237f447e8419220100a635983990e3a022436c86d3063604f41a8834f09f607cc01441cf99f611bc5b68bf31e921cdc72f873f0e4e37540ac8d8d0662429a0e6c14b0fce11dc0c5914f236e32940e78bf31baa05ac12f8c0712c6127c4c341ab82962db45f98f490e7e1c9c0e681ab1ae636341989206839b2db46b9821f17e61f9c0c591b7194a07340e7c02d20aa0bfc75741cd9baa09840b59097218225aa0e5cc4909ee362a0d7c1af037b13040644121819a475c09041af819206bc62580b5036506be06481af0367131469f41af8192106c05b814917e506ae35983990e3a09747298350834b100c23b910b0319068e16191b4834308e494a419b9922389c656418d880611dc43b90bf0d563e440669228830b0f3c5ba4183800239ea0b9c72106da1c5a0aac4f71b1d054625e8bf4828f0324260814682972fcc625841b029313dc6c64147819212ec6fa4145a0ae1a3407341438d1a0b820a0cf091b4904f6390871d0f461b4c3f740fb8dce46b407d41319c3a34240c38d98805b1acc01641138226300a08ac34b0285044e63084f71b3d03266fb80c90d25040e1108e58819336e47058df70206044c6fb81150192443c8268bf7189e043c70641159bee040c05a80c8822702dc064410f81420864136874109d6157c28891bd0fe61fe439c874d18c9040e6a184db1bed03e613691bc81eb1cfc3c08e470e6e2ba462780f91c1903c62ef856904da10743a080a11cf62ee45f08fef18a616cc102853900b60d9474d40ed8e4e391c2b580e504d2474c60440e58ad63ac413491911e6502ae08d853080f301e46fb84df0155034e13585f71ed903261e78b708157005c6a180798996131c00b8d3e80d34ad437186830721015e00a8d48802f015c6fb8057002e01a40598bf680d3015c00b80151b7217f41e090b11c1a36446f585f700da108c3f9919e80af015c0348079002d015e0348057015636342f3806a817317dc3f940ab80d236d203cc0b317e501a60348057002e02d41e785e501662cb45ac806b8ada09ac2fb89c280d30f3c00b80b516c1015e263802a802f136400b8df6804b40dc7448306803315b400c90f4802f015c03285e708321b2c26c86ed0af2158c6258017004a35ca032c4d91b69015e26c802b802a37f2012cd8d004315b41378dcd00331e0c2da40179f16005c05d8021003205040c140198092447411c8dff078200646f940218176012400b8ce50d76009408d8cf5004208e402b8f0705b211740d2402199ca009401580bb0092046c67a80170d6a1aec35180151dc2015c16582cf1ef642d431980212342)))) (q (q (q (ReplayFast.packedGroup 6 0x1334015c0b7016a2fcc62580a318962fcc6fa8001005617646fd869101c9020e20f8f3c80ff183400a860a805700042ec8dff1bea00ac29986050c0637ec6fe80b50ad22fcc56f8adb189601fc0c187411baa13ac01890371aa235cc0678ca480631cfc09e8736805702d45f98c4b0146312c6fc8bf31bea37fc00085d90c0e37ec0158049006237540418ca51aa212ec39f8df70e4e109436b8d1703c633ec6f384691002019c0bc84b509660fec74080351b1a070c7f64083873237d408d80a7015633ec0618f0302f20702018cdf50bb21a5c072402b98962fcc00bc53d1ae5000600b80010dda11046da8017800213640738067013e000400b841f057e02d400a86ed0056179c01880b70802445c238827d067e22e429b83910ae20ba42298083009238e41d5408384b227d2018c0b7013e000400b802b01e22fcc04f80b5067e00042f386ed006204444da82390105044612980150dda044413e8a1880633754018838502631dec04940f1805602d40988c3301e22e4a098c0e70002027c015813117ae179c00b841f1e7a144420e879917b900ae015809e81cf039c14380e71b69050601f816b21f5039e04f80150002005c0a081450bfa02dc88b80b50782039c5c88c5f188a0e140698c3681cf0f0405b814301ce2fc20a2c001013e005c0a091171baa0e1405b80b5002a05145c98c690bce034c61c41458002027c00b8141222e37541c2802b0bce379c13690db17c105060a080b50782312404f8015000205041e080b717e2050c0c183c109a6366a0a1c3c11be1050605a8c4b013e02dc0a08bf3016a00ac0c18d9f1bce07341ee8ca48283027c05b8001002e005444d8131180630046058bb517c211a43a6828d17b904c6051809e81e340dc39f872721ea30e2068c5111e7902a63e48d84813f027c26c80008143104427b8096813f36d405b8dfb03ca2fcc00085f30152027c652900f0e7e391c6c682690dfe0a4204fc00101521a44346809d0be61bb4023811b1bea028467d8d8d030609a427b870d1bfa102420d8de71bee413424a8f8d238a22cc1f481dd0766286436e836f0dfe2874097809e815302a400040cf81560ad42b982391b4502a62f980e481431bb444d915d244619ac7b481bb0152088a03ecde70e1a3632000c0b700fa00045ff8015016a315c6e08e1b0306365a000c0a1000201f42bc8a3d019e0a1c06886bc8143033c03e80010af228f407880d10a8603c403e80150002028406740d180ce107c15f80d08143019c20f82bf0af228f405a8f3d0772116422980a10c96043e0878183012d043e1e68e1281e300041e08bf1000201f405a83c1002a37c462480e78782060c6c5407d81ce36f4073807d0002033c5f18dc1016a30f4078828700ce107c15f8abd021e1af43e28f3d08b2148c79682030d1a403c39f92031b7d043e64d87c9191503c6377828681cf0004067814301e22c541e08e051bde3864033841f08e2424457b83cd07720eec708845908a6039a078c001016a03c41e08df317fe04c462b40f1819e00042fa8143016a0f040788bf517e2294452a8b8f08e2019c20f9091079a2fe482683bb17fa433c291826d1cc22532078c0010782033c0a1807d016a051c238814100ce107c84880f1182e299c807873f096e0f3462887c5209a0eec22c814518a903c6238841f2122019c15f80f10f8a413408783bb08b2114c57c80e78a46147407340f1829605d4807873f0e6e0f3472387811cc6384c5768af101e105d61e68ca88297104427b8d170f6e05e4646803f201e16bc732873b00121d4a0a0c0b50281051e1e08ca71bd22b9c5718c4d201e1cfc39b83cd1c8e1e047318e0301e2413470341458a460512073cf2d01ce0f5c86e4141989210440e5407d8286033c03e80011b820a1c033841f057e2af46db847121220f340cd8dba80fb000403e8e19016a2ffc62b84110c2104c60ba810f209a386a03ec0010262033c0a18141073247dc86b811b038206645488193083e4014033804700fa38120a0c141073247dc08d81c1220a06645488193083e4014033804700fa2fd20a0c141073247dc08d81c103322a440c9841f200a019c023814700fb41fc016850900f9051e8fb811b038206645488193083e40143074141878202d4624811b073207040bc83c1082241443c08de902821acc38e86c9177237c20a1c4cd000104c600080b502622fa46ee8c43082213dc6c441318002033c0988bfb078237bc08d8047028606848614143878237bc44d82611a06051c0ac8980826300042fa811b04be2522085c41109ed000605b80011b6903463e280d11e7900060008bf281a3116422980a18a3a0282051c01500bd02862918f2d035a080a000c001002a02d4625805f83b637f2000cdb500022fca018c03111360342000cdff0262000472080b503a500060f280cf0262017c20f8001014637f40c180a10432042c2d78c910227011c293410b8216052c39f900e81470e64049873f096e1e040898dfc800337540a1815902d606f42ef856904da10740f080a300020244799873f065e487a0decd15113632da0a1c0930e7e12dc72387811bfa177c13690571772050c148419b841e1f120a8cc071eb5052e44d8cb703063242089d05723ea2ee2085c7270f0213c423e818f060612d462386c91772369a02fc0b50296) (ReplayFast.packedGroup 6 0x42c0008341209a001c068805d082201440008d271a5a3484032800d010903e602880011a59001e068810b00a200045748db91a860f046f5904d1c1a001c07c91f10a221a3479e83e307de125c700411b81a22fdc05384c91791046620383da8227014400083410782113a085c0d10a1503f607e805081a30344266810a822301440588bc8821f000405e410b80a2000479f40fd800217e2068c0a701a2136c0288689068103962fa826901f901c629a819f00e245aa068c0a701a2039207ec10101b21e22068c0d109b63522068c0510162034407ac4db1855034621780fd083e034407e8403151e03d207ec4db1a59034602880d101f3177413680f90ff21e443a68291036a3fba07ac0071f1e47c2078cdcd1b0903960538f4081b3398c74390072105029e0008050812f014405b910480a30f3c3d683cf00a206940538b350822025c3108b2c812f0f3c07880d908060f3c0728a39147601442bc80970f9a13645bc40a780da029c072c3cf01ca03c62608b7081cb0f3c5bb80d901e203d42018f8d0d1a0f3c59a81a5146e039402840f1879e2ddc0d280fd01e22cb207ec3cf0166136c5a740d9879e13345b7405b843e016a06ac6030aa9016e10d8363215500c60188f4880a30f0406c83cf16ea016c1e78a3d00a203f47c581a5002a2ddc59a8b5302162dc40878b73044203545ac410f834a00545bb85e904da104451d8b5900321b2c4d28b7882170054040405181fa3e2c02d83cf00a212045b74051883e00540d28b3516ee2d4c5ac85e908221e64028822681fb016c1e780fc81eb03d40d240fd834a005407acb35165a2ddc0c18b5880b7016c0c240d5838a284a02dc3cf00b63e2c0d2801516ee17a42078b5301aa2d6202dc1a5079e03d40368b3116be02e45c687c100b503d600a81a5165a2ddc078cb59017302e420785e9164903b626a84c918d90146028880881cf37648ce8c3a81cb001c8f840d5a5661e62042c26b010a00642508fba81530e140a040818802021c20f8471072215c429b928305d23d0c04040a78f824162051c47709dd0286182817b02721d1480b800b001204d4127407d883e01f204fc4031f1a412c2388087084a3d0c2168f01012f100c04383af0aea10848258f8d026610b422983208103114c099407d9d520ee2038c3031fed01966a48d27044e348202fc18f22d501762ec85f10191016e1e68b8a80ab15b41b0403788fa13ba015cd59071a035408280fd061e4952012c6ed0c060322010c22109da010c72189012025005e018900e800302d400b80010042009430280651b81009605b80171b7a0084012904d1b7e36d461e80a917c5009600b82308043005c35e8db4802f02d400b802b016e00040108055078200940538bf0804b01240008037209a068402e827d023206fc038805b0cb615342a3802480ab02dc5f98c4b00be312c05b8bf30042000400a904d00fa16da010c02100aa02dc2a14055804200ac000807f002e0204303840100aa1abc15e90bf021e30d46218c1f02b247946c040818042000400a85b70142192a010c0b717e6312c02f8081189600ac000807f0042000400a85b7016e2fcc03f85d91baa363407684f70e7e106c82f8df71a2e33ea040c0010102312c6f384171bf217640f48dfd0e96144c8ec8d8c8103312c6f38417016e2fcc0008015029216da012c0251cc1015600a805480bb08e402481a10232016c2a38113016e46cc0fc825f080216347c6849501ce125a012c05d0c121004012405d8d6606bc83f871b0f8a1b6c751405b80ce3cf48ff83d90fed015620086af006e094c88b90b322160d44778847508e644ec38d86572169009612986bb1379008683f83990d66015200bc0b70002027c00b8bd5016a02dc5278a5317e62f6c1d885d903622e3c208826900422fe48268bfd0ada43d43cc80191f76089c2d4877f1d0e1444102836500b6086410e87710f123cf43d082c502260a4420f87b90fc62e745fb8539098e07648204021971e09a40e28bf304420d2450985b7002a2ff200bc0b5013e000400b8021004a30d461880cf18a90096000809f0056005c01082bd0bb201740408605012e060c6bd8e1b004a131c6ef91171c19025e6b38d97098e00946c891171b11020604081831af62a2470940819b2a359c79c8d9280bb000404f802b016e005c01086070b6e097430480e5010100862ec8015209a16dc04b856b0216314472d8c30802f027c00085d9036236346b98adb15be005c625904d136e09a46fe8219043a15b46e6841d014600847dd8f2f02261df40d9860506ca32943f9805b00ba37fc0a987592515039e1f78ea30f8903960d7907f07321acc3e28f3d086a0d441aa854d0a3a193c75f871a819f43d4055c727139d027e05b922f000202d404f83c1014f362c624841109ee060c2db80151be1027e6258de71b1a35cc02082da802f312c00b8df881031bb403380b7006e027c18b8091010211c420f9091057e3cf42a685231cc2252a040c7371cc61cfc3c084b70822029c04091f117723fbc25080f4814f1304706409f8226027c2a78082814716dc0189036813f019c023811b0862044c7bb854f0dce47fa02ac42100ce326479e805521c214247c983fc805702dc05a809f17ea31340158e070306363a015c02b013e31342088bf5000200540aa85b6813f)) (q (ReplayFast.packedGroup 6 0xa200fc0211f7207343768029008e037c67a809d24ee108403382bf0062069c080904d0806447c04380fd01f61b9c22e801f059a0b7411f40fd88420afc1df90750b72267c19a844501ee0ae449081dd029e04d206fc0670842100c04381171e7a32642dc845d08e6267a018c403010e457406f88d9006211f41878312814310e421b929d24220eb2010c0210325020e26284d103950086010804589a2015a010c083035a07347dc80870806039421283af004204ac02281a500a2389c050832503cd00862b3904d1e7a066c02885b90b8a41cc134802101da263488d816103b9039626281a0808b413402280a1834a01440cf82690ced020e04e80be808b3c0443b4037802e0512018c425006d005e00b8031012d005e04e8017035a07ec046811d00ae3e2c0224017823a015c0e680fd032606cc0d78017010a15a413680e5036a10742d2809d0106446c13e81dd07060544050411d839a03f40c9826d0b4a027424281630892262a07ec0fd013a07ec04684d100ae1c5402240fd839a09b42d2809d03f602340d68fb509a2015c022911b01fa0772080c17b02010396039809d017e00c60c1803101ca3e2c04240e5831a0214018805302fe0392018c09d036200c40468019023a00040d081ad036a0734029827300a100c60e68001035a02140d781b3006206d208ec11d03f600040e68f8b036a05fe0bf80ec83d3437c02840e5883a02747c581e91cf203920fec16f03f104760e6809d036207ec0468019000212740da81ad1bc61d143a58f251c8e1e0490c826d0ad2177c5dc857f18a60a448218811221102e605c8127023907ee0428183839a060c02841f9807603720fbc015004907d60ac865483e7127403c41f18c0a14ea0f7c1fb1e0a07fa0f6c6c502de1f943f48e871f52495a0f5c135113606820f1c3d317f106ae0d581e180e6047a0d5c097031b00040da412b8c760cea053c0c3018e2da409a40458032029c022812a82ff00f4029821f0e8504ae0d880be814304d40508050808b0114041812a82a306c40b08927131245d469c412b883a03b40d68051039a49c42b681dd1f7613cc050817902fe069409a916b0342107c0a84083883a169407680511f6a07343cc812b0a223eec0d2817f01060682080c17f023503f608087892012014205bc2dd0a562892050c14f0141029e116801881031b0c7aa915d0392434200cc057012e029c04280fd033202dc3cd801900a607346f187470e623e2c0d580ec803310747c580b70b4a07840f180f501b22694040826d01f200640dd40fd816e424c0cc800d0b4a3ed40e6826d1bc61d143a5877d1c8e1b34076911b03ba014414891c3070a04d40c6819e81e3117c07e40e581e2039200cc5e70d9600640874115a17e40ac35a844d087208a2003c007022907a6003833e83cf001c19841e5800e456a0f1c007147d07860038a4083bb001c6ea41db800e356a0ecc0071799074e0038c0c839b001c6da41cb800e38aa0dec007180906ee0038b7e836b001c5b641b3800e2b6a0d7c00715bd06b60038dfa834b001c6f341a1800e37da0cfc0071bfd066e0038df88333001c6254193800e32920c2c00715b905d60038ae082ab001c6484153800e32ca0a5c007196d05260038b3c828f001c6414145800e37f20a1c007170904f60038dc88273001c6ae4135800e33ea090c0071a2904760038cd68237001c6874113800e2d2a088c0071aad043e0038b5a8217001c6d040fd800e370a07cc007170d03d60038b6281db001c6b940e7800e35f2072c0071ad903660038b5481a3001c69140bd800e35a205cc0071911029e02a8097800e34fa02ac055010b001c5f94057800e37d202ac0b725960f4c0064051800e3632006c007016e2db2003c4db00a200040068057000d003626d8051001a000402a8d2d010a0d0202ec38901a5015626d8051001a0004088400d801a014400080f4801b02740288001017a001c7c584db014e00342088007002a352469080551a4d00360538007002a352400680a70bd234b2006c00d014e082c003809700a20114938800d014e0d040338411002a35246908d431a5a34cc02e8d270a220d0c7dd83bd198a05e49224097814e2f22006c411001a107c028806707761444053805d800e00546a48d211a4e1e64696400d812e0d02003c00700a2000486c4007800e017400684db00a200041a080fd209a3524042c0b91a4d0036006805080cb022c090405d89b603e2006c08d021d001e02880d1023600040328007016203b4615400780ca001c068805d00a2000408d810b010a03641d8904d0162003462e84c9185d00360288045016208e400684c90ad2446c6ec8c3b01ce45c43c58c271e4a1d443be80df0afa129c60e84eb01c103660688112810b046c042806581a201948c0813480cb019400380d100ba046c085813901b2132406c911b078201446ec80e51b3a41346d540d9a23601440008341209a34ec6b18d2b068609a406c8cc50fca473408e41398236001c88d80650822034402e826d027213246ec83830202039487c878b02f63c948f8868d023a338a09cc0d1026b014400084c11a85019607c80d10cfd00360068050800f034408d800700ca132402880b1189d021602880b1187901960288001001b02c46154007800e1324028800102160d048268d4900a2) (ReplayFast.packedGroup 6 0x15ac7a4873f096e15f431b87271c8e12740d781b31c863acc1478c5305223fac126821b038e0d5c33984f50faa1e8430980ff08661172035c1cd00a200140da8039035e06cc20c826b0056015c035819f256206b47a480bb01a61c4c39f87a5096e1c9c235846d0476437c31b84e106461a6a037c051039a00140da802b00ae09ac2b6803901fa01bc0d68027012e4ac40cf87590fe61ce43be809521be0c0c0979147026901be13584191e9217dc3d287f3094216b2008ce5f08de472c008806e80ff03f40b8816b00ae1f9c0c9407b80fe067a03bc11300a1011e0148145035a018c147828b0bc6011c0cd4063805205141358050808f14041c48383033e14340ee4027811a0014013401d828a3ed48ce80e701790016000809709ba067c0228005003a04d408680850002025c06f80930e6e397c39f872720fe0774262805103421d740fa401d8002025c022810d01fa001400a81cd0002025c06f817509c6018400e819309ba067c023826301fa0054042803f035a024c39d8fa90e7e1c9c0ba84e300a215ac721824b049a03b400781c30606036c151804900c20674044803500c63f74133810504be1acc1cb834e808f14d4072400d801a315200ec061008e1b0c0668f5524c21c8c635801d2536020403b825d00f5037e08680850002025c0b3815f029a059402b8193026a07740239167092901fe03f8078800b014400281cc80bb47ac07140058002025c002810f028a067c2f3805c800b043c01d8001000a06b404b81451f6a034c1c1907f03b9001601d800508ee100480a4005821e00ec00080052136037c04b8135029a044a06fc001012e043c002803b028a04d40d080b902fa077465780df0325001607e800100c202240d68097028a04d47da905304d605348b8873f0e763a2c08981dd096e1c9c7d48219009208ec25380bd09d600140e182b5006a3f7c0c9411381da3cbc0a2410f821a021201dc00d0075043605880fc820312fc0d040258dae009207ec00d033103ee35882570b3500660d8801881eb3dd4126407380e601640e640e7856a077206fc4010baa1aec4e340d99f5207e201dc03b0331033e18e8305004224aa01dc0570076027205ec093010e1cfa02cc059036902e60d08051228a04d204fc0b10109016607681a5043e0164956409d89a2025a045c073018100ee02b803b0061021e13585df096e391c393823b051e1b3c27589ca80a703b40868050807700ec0298001010e022c07a81430292354425d873f03761c9c04e811309e249e4087409d9aa21cec7d4816d007e3ec2045c0390116324c0b680df0976025409e873b1cce3ea406181f88117022c0a58f4902da12ec39d8e0d1f52049c0fc8fa1024102463939278810f05140e681ad031a15a447e8f4900723ccc39f868d0d221c9c0cf8399010e0ad41a780510606413a043c18d039a023400080ed043e3a3c1e48263034a4a5c25d81a0807700c40a28053010e073401d818d011700e404580510ada09ac01580910e7e1c9c126830309e20682045c039013a04d201dc9cd0075021e0e68001010e027c06c81490116354204fcf490e7e1cec3938fa9013e43d401590df01721c0c073409f9e921cec7d48731017a055410f816d255a00240fc409d9e321cec14a8192810f000404380d9019e043a045c73f0e4e116a043c087026a062c41983031e921cfc39381e8810f056c0768f2f00a101be0ac813b026e0c8c0bc8d7f0261014e059808500ae05140ee8053031a07347a4873f0e76064c02887271f521b3c00781fc80a706340ee81cd1e921cfc3938051238600ac0f5403181660212015c0390832119c7b8809100263c8a014c0150359007e09a81dd0d2e01440f387cf030d005e1c186970665003600b8145002a00348498001003d0086343831907210036010800d039a03b401480508043003402980fb0116021c00f81cd0056226c010809d00ae077409a815d0d2e01440f3856b04d200c419b806f02f2067c3f287b10dae15fc19991a50bb20df41ad409d813e0e040dc8ab68043022c88d800d00ae03ec87183e907ce02740f080210077133c0cf402b801a073407d808b030a03f402b802b03ba01440c9816f0076007c13481ed0be6067c68b8135024e01bc3a7402b803e022c07d800d030a02740f090e307d20f9c88d844900ae094427d84250b8200ac09a819302ae25fa037c26923c9008621286030dae1ab40108ace8057063c0c4806f040200aa07ed11b013d03262ec85f3019103ee07e81dd01f600340fb8053034207340cf841b0be60e142a8805081fb003402981010342073407e80508203022c07d800d03ee014c88d81a1039a0144076819f0836087c2f990ea81fb09cc02b40fb83c2003207bc19b09da03b2006c08b001a007a06fcc93053e339a018c305006102fe00081ba817715ac799408b803e027400080ba806f022c23b8390803f025c01b8015003d01ee4be897700f60a0c4b540678bde3f0200fc017003e0512014c053005100c61348ffb188d00a610f872d2559007e00f80448043084c77d401f813a02fc7dc8403003e0084014847104910086010802989ba1872010c1f70255007e7dc84030042447c043804724ee108403382bf003e11c429483af062615d47e791950c661914353864904b6461407b401fa09a073400f807f09ba))) (q (q (ReplayFast.packedGroup 6 0x5e0ee80290d2e01442b5801501fa04d40f3801f030e023c07a400b818203f402881dd012e07341c184290112100c0058017026a01fc010401781fa10a40608403030a05d40028037014215d4099400b83ba053c0b081350146064a001c1d1012e03f402881c5039a002c0c98043000602140af8113012a00a439f873b0e7a040c39387311f521db40cd8feb04c62c1c0bc8017036a01840e680fd118e06dc09a83890a6a036a00bc1d1004d000e00580050892025c0058193000601440e68043002e04340da821f005200540e8803d01ee04b41208125128100f60c980290ad603f4013872f0ea21df4463813522ee01c406f81a0804f03f44058072802f03f40158051028a43d43bf877103a2087c02990130bb201ac47e84eb033e03ec0d6400b839a000c0e88005012e03f40059027035a01140588443088a06d401380fd02ea06147ce8016805702c40da4027828a3ed4029400b80a207340e281d1012e02140058135029a044c01481030336011404b80050182413426e819f1e0207da005c4d100ae457418180ab038a3b2c763805e8007000c0e64009860645740f3400383a2001404b8175030a03f400181930012002c02b911f04b61ebc00bc4c50a060682005c1dd0012002c04b816900a2079c25f81c50342009c0d680171ec63b2a013c051026a077404b80fd002a051405880bb22e1002e001819301fa1fb408080968013000c0c981dd03a2025c07e80850082059404a873f0f6a002402b84bf0342009c09a91310606005c0054027812e015c0b28041012a1cf474281d108d2122c34b800b805201da004c1dd010a059402080950e6e397c39f872703a2002409a84c50342002c23880fd084e0774042816509ba12d40cf86d700ed002e04281dd02f207d4028400981fa1fb40724003812e077400481b5054a058402180030eaa1cf407e8095013d002615281610086087c004800303aa1d54005873300e9001604b802b000a064c01e802680131dcc3ba87550e6a48cc00492ac804f009c04281cd034207741c18129026a12fc43b8056807b073404b803d00ae00ac080403d812e009c042802b034200140c9803d10ee04d201ec129097e0e2402b907f033d001604b802b0106025c01380850056033c05c81dd039a01bc00281b5223601440768053043e07140a2803d05260e240cf81f7023d00f600281b501da087c01e80fd0f161e343b7873103ae03dc40580588173073403781a1017a04d400281b5070603541498225033602e40a280df8996036e0fb819e81ab1e3c3b68fc4819f025c01580bd039a009c0428029035a051481380b903b902f6013808511b2020a04cc027010900868cc897d0132008205dc09703ba0e0c09a80fd084e02240da80bb1f6a06b47c5840501da008402881e7043e46643c2896e8177176404b81dd070604d407e842700a204fc0f3919912f6026403fc05103ba04d407e80891f5e033a015c09700560112035c5f30bce017e01481448057009c8258084804f009c035802b034200140da803901fa01ec03f86ed007602941b980bb00be02040ee40bb800a06d401581a100f607340a2807f0bce014401d8039222e12540d6868d017501fe0cf807b00fe41fc01d407f80f601ac01581a1000a06d40ee80fd007202040bb8c0700be00ea03dc06b005606840e68005036a00e47a4873f0e4e01ec0cf8d1700fe014406981e70dae03f40288427032e1ab41fc85cd08f200a40ba81850732342c34686a10a3602ec2f7819a80ff17643018eb3033501ee0e68005036a00a47a4873f096e00e42f980510ad602ec71a868d017901ae01581a1039a00140da808d01fa098c94b81a500d63d241e5873f033612dc028826b0ad60514013819701aa067c71a80570056068407e8027032e0734028826b028a01ac00281b500721edc24a819f0d1a17cc05d4027804e025a035c063039900ae0e6849d00d600ac037c579019100ae03585d900a212740e68005036a00a40d6814500f200ac0cf92b100ad01ae028849d039a00140da803900de077403580bb005206b40a2802b00a6015c129907f0d7601ea035c005036a0734028806b00de01fc0ee849d0d1a036c01481ad028a00ac029805704a641fc03dcc850a0201ea06dc1dd039a00140da8f490ad63acc39f84b71c8e1c9c2be828f0522034c8c18feb09d618dc10c835701da071c28a84f50326048c3ea407f83ba00e40d781b3012a1cfc39b84b71c8e1e043938e5f051e314c14880d3043e086c112835701da066c03f856b017615f47f586730c6e003c0e384f50faa1ea43d08f1703023f1a03fc029035a051412985010ada1d644ba819e80df01ac02881cd000a06d401c80fd063a020406d80bb00520514013802b00de025c02b818b00fe451c4b28f4f12d1036e06d80d306460ca487d40db8e4e3a1c39f878903be0252069d0df049a05142b5802881030c74028813503ce3bca035c051039a09ac0a28005036a01ac84380fd085247b2035c051093a00140da8039011a03f40358145085200a47a4856b01761cfc39b84b70e4e397c2be808104c6034c0cf81f7033603dc1e581a519021bcc0bc8135018206e465781f5032646e40ee40d3839a00140da814500523d2439f84b70d1a01442b58e35017b125402b408180a200140da803900d6051401480bb039a) (ReplayFast.packedGroup 6 0x21404c803500a200dc7a480450e7e12dc73684eb00da004c0ee825f009604d4023801b005e07ba009c4850ad6073401b8007008a00d401f8f331e921cfc25b8e6d0c6e1c9c3c081b3035e068418e8043028a09ac25384190b5a1d6400981c71ee219c447d4043806e421c01b83d30086066a036c05f00d70264000844880d3001c0324067800e022a032c00903b1018e11c81b4809301240da4061804e01f202ec029016d00ae01585ec80b700040f2404580de0732020c007017d00de0c68002806b00040c940318002054a008c1470003000402e81a48003000c0308043007600040da800700c6009c0148035008200c40d681cd034205140428099026a15a47a4805b0e6e00440ee83b90dce42947518531008a29ac0764031800e009c0148065077200dc0188fe7008900de2008e9708ba160421d803680c7073400180630bb20196030800700f200540c2819f03e200ea031c003035a001c0374061801206aa02fc0350005017602b800280b700040da8039000e03247994059800e068202bc0010d09004600880fc8017002c07e40198032026a029c01900d1013e80880fc809b451c07e4047a36e03f2022cc8101f9010e40580fc80831f9c07e403d815e03f201bc019072100d605980fc8063064407e402b832a03f2014c42301f9009e03680fc804b01e40cf402180321bac34085a2803f423c07e401d800e000a00cc08901f9005e31686190899001e07e803100321964364801d000e005c05a8197084e022400f83b100da320489282630dca18a430b862700760f940cf8145039a06b40da806b0ad23d2401c8f331d661cfc34784b71c8e1e0411d828f00b616c200fc01f016a03c200fc0b5036a00643648007002e067c0d2814500d610547a4873f0f0216b40284019802e006200ec007002e0b4431586e50033029401d4007803a109c00b803b032e3d6c059801904b2001c0df870b1295001e21380170076065c059801d1eb6301c00c8259000e007c16189aa803b065c00b803b01660064359839920fe445c0d181c08033006400b80b5032e02cc01d801d0036013c5b481b5010a064c7a480a70b5e036439d401d832e109c00e801700763d6c36a84712122320422c80b3003e10d48dd80b501122aa401086330c9e111401291170802045413d80d70b9500960da81ad028a07340428f490e7e021c0284021803a065c6408263016601b400f80b5011218648eb8ea901d2226c82a81dd036a021401c8080803f02cc04c401d832e40bc01d8017802e01b400cc0b50f35005e0598197010a01ec00c80170da21b745684019802a02cc042807b2382065c2138089086e10d425c848d0231005e05a811f002a00a402891c104c602cc04280b5036a07347a4873f0e4e460c0768175030a01ec27d86330c8e19043278017033e00943018716802f02cc04280b5036a3d2439f87271c8e12dc2b591c104c617cc71a83070522015c0ee837d00e24452007c0f90012000409c400d807e09ac8634005800a02cc0014005800a005400640058b4a001404680190005002e04484f8801306c40014005890a00ea001c00b0076000c0768005010a002c0a2809701fa446c0e6800904aa06b47da802b00a209ac0ee8383080603f43b491710f1604d43a8877d1fd602b400782fd032500260028085000603b40269002800b47a4005800301da001404b80170326002407e81cd009201840a2808900a215b4135801f0e7e391c393824b03861b0c0778135029a00740d680470432128a00fcd79003e015a004c1dd02ca07340a280510076002473590de802f025c0e6800301da0124005814502be00fc00b857900c600840ee8383028202542f1873f0e76066c3938fa90a0208e4028856d01c2092a010c57904a601440e68063007e057c024856d012a1cfc39d8e470e4e3ea4023824b0432003c0e1805c802f00fc04b815f039a000c0768049001605140d6900f0e7e1cec3938fa900a2021c36782a322f1002e04b80fd0052002c03081cd002e064c086808502be403c01f873f0e4e009c01081dd070600d4583805104c6020409880d300de0c0c1c64035812e03f400581cd00c2005c0c9810d010a009c01081dd0706403c39e876d02be05e40db402781fa0674755929f026a48e40d04021800600a400580170326025c086808502be00fc00a900f0e763ea4028831d0042037407e800b002e043404280290326403c39f8727001e031c7f5813504c6156a010c56b01fa0734807873b1f521cfc393803f02be03b40248061011206bc0d98175030a0374061800f018e031401a8fbd1fd604d40e4835d04c60b8c29a82e5019209943d58f32802f002c07e809f012e011407e800b000603b40248061012e007c39f801700a1007e0ba9053012604d40b2806503b9005e014856b030a05d40028443088a3e7407e800b011a000c076804900c210a404480970e4e005c8eb80350c660cd40e183911d963fac24783030012098c00f915d0d160ad45838379021206a200bc4b7030a05d422184451f3a03f40e6802900c2022406180eb0196033409a90530e6e397c7e484dd0342067c1d78f011d5639d4133819b00ce03ca005c00301da002c00b911b0181007e8eb80350c66070c2ac8106802f027402b400b800a025c07e81dd039a0e0c005805702d2005c22487ed0201)) (q (ReplayFast.packedGroup 4 0x67c0a281a1008e3a8c36585af126500060038005002a066c00080990066007c74b801700b90036006818d00c900360f1800b0c0a074c0458007098606f2005c003000e009400a800b0d7610040068003000e00b483f910b20fa07c487084750e3a00ac375400d80160e64001400b8012003c011800b002a00040e6800503ba00c40ec80111a86076c693811100b600342f1826b198a04c4010837d21361c841fe804e801f002c01784010b3215c400a801b0046000400281dd05e613fc0188d4300ce003c02480630cbe426c2af80610ae60062018c1cd000e01040de80311c1a042c01c816b001a025408d873f01220132017c0230a0201640028015039a076406881db00b63cbc69340238046006c0008005013200dc1fe801f210d008e0f9849d002a002c0cf802f0046185c28281cf229219848f34023802a00042008023007e3a440e7403f8c5211d472440239a6e005400084010e421c7433682c70592008c37591f9092100be002801509fe44a40e7863f0cda0b2417c8ef680171abc01286af0802001c00583a1074e00142c1806900b625f200dc01b03ba001400a8025000e0086045800f839a002400780650022076c69385e704d602a200dc6af0e2e05cc00280150802331c0e7802105be09648834013800e017c00081ad0342) (ReplayFast.packedGroup 2 0x12025c00280550002000c00380db00750016000808d00d5000e00e86ed19ca00060018001002600040d6805f006e073400380ed010a0264022821f00ae069474780270052098c01e90a5003d000601b8005011600d401b9087001600540008605000e001400684010052007c02986e70132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28332 : (runProg 6 (evenMask 217) (s28332,get4 s28332 0) p28332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h48 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2240 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R Z5452 u22 22),Z935,Z935⟩,⟨(R u101 Z1939 101),(R Z7001 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2887,(R (R Z7754 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4304 u60 60),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1199 u88 88),Z6238,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2322 101),Z7193,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z524 27),Z4686,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1446,(R Z6570 u104 104),Z1446,Z1446⟩,⟨Z2580,(R (R Z7358 u34 34) u98 98),Z2580,Z2580⟩,(R u48 Z3284 48)⟩,⟨⟨Z737,(R (R Z5098 u22 22) u78 78),Z737,Z737⟩,⟨Z1617,(R Z6859 u104 104),Z1617,Z1617⟩,⟨Z2781,(R Z7544 u104 104),Z2781,Z2781⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4055 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,(R Z5750 u60 60),Z1002,Z1002⟩,⟨(R u101 Z1996 101),Z7059,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2936 121),(R Z7774 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4354 u22 22),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6370 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2398,Z7244,Z2398,Z2398⟩,Z3188⟩,⟨⟨Z608,(R (R Z4904 u12 12) u78 78),Z608,Z608⟩,⟨Z1503,(R Z6626 u104 104),Z1503,Z1503⟩,⟨Z2627,(R (R Z7401 u34 34) u98 98),Z2627,Z2627⟩,(R Z3316 u112 112)⟩,⟨⟨Z768,(R (R Z5145 u60 60) u78 78),Z768,Z768⟩,⟨(R Z1656 u88 88),(R Z6909 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2804,(R (R Z7607 u85 85) u104 104),Z2804,Z2804⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),(R Z6000 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2112,(R Z7112 u88 88),Z2112,Z2112⟩,⟨(R u121 Z2975 121),(R Z7815 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4420,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1356,(R Z6458 u88 88),Z1356,Z1356⟩,⟨(R u48 (R u44 Z2440 44) 48),(R Z7295 u88 88),(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,Z3207⟩,⟨⟨(R Z665 u78 78),(R Z4946 u12 12),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1535,Z6765,Z1535,Z1535⟩,⟨Z2660,(R (R Z7447 u34 34) u98 98),Z2660,Z2660⟩,Z3380⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z5318 u22 22) u42 42),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6931,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2840,(R (R (R Z7651 u34 34) u88 88) u98 98),Z2840,Z2840⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4188 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z6114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2221 u108 108),(R Z7146 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3091⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4542 u60 60),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u91 Z1392 91),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),(R Z7326 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3257⟩,⟨⟨Z683,(R Z5049 u12 12),Z683,Z683⟩,⟨(R u27 Z1566 27),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2697 u100 100),Z7475,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3451⟩,⟨⟨Z914,Z5371,Z914,Z914⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6971 u88 88),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2864,(R (R Z7696 u34 34) u98 98),Z2864,Z2864⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R (R Z5479 u22 22) u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z7013 u104 104),Z1958,Z1958⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7759 u34 34) u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4312,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1219,Z6258,Z1219,Z1219⟩,⟨(R u48 Z2345 48),(R Z7207 u104 104),(R u48 Z2345 48),(R u48 Z2345 48)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z550 91),(R Z4700 u60 60),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,(R Z6609 u104 104),Z1470,Z1470⟩,⟨(R Z2590 u98 98),(R Z7362 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3295⟩,⟨⟨Z751,(R Z5104 u78 78),Z751,Z751⟩,⟨Z1626,Z6871,Z1626,Z1626⟩,⟨Z2792,(R (R (R Z7578 u34 34) u85 85) u98 98),Z2792,Z2792⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4068 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1012,(R Z5870 u60 60),Z1012,Z1012⟩,⟨(R u101 Z2000 101),Z7065,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),Z7795,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4368 u22 22),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1330,Z6394,Z1330,Z1330⟩,⟨Z2425,(R (R Z7253 u34 34) u98 98),Z2425,Z2425⟩,Z3195⟩,⟨⟨(R Z615 u108 108),(R (R Z4908 u12 12) u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,Z6682,Z1510,Z1510⟩,⟨Z2641,(R (R Z7415 u85 85) u104 104),Z2641,Z2641⟩,Z3339⟩,⟨⟨Z773,(R Z5181 u78 78),Z773,Z773⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6917,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2813,(R (R Z7611 u85 85) u104 104),Z2813,Z2813⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4138 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1063 u22 22),Z6034,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7128 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4456,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1379 91),(R Z6486 u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2444 48),(R Z7299 u104 104),(R u48 Z2444 48),(R u48 Z2444 48)⟩,Z3211⟩,⟨⟨Z670,(R (R Z4962 u12 12) u22 22),Z670,Z670⟩,⟨Z1544,Z6770,Z1544,Z1544⟩,⟨Z2675,(R (R Z7451 u34 34) u98 98),Z2675,Z2675⟩,Z3386⟩,⟨⟨(R u65 Z859 65),Z5338,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6936 u34 34) u98 98),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2850,(R (R Z7662 u88 88) u104 104),Z2850,Z2850⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4222 u43 43),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z6132 u34 34) u98 98),Z1151,Z1151⟩,⟨(R u37 Z2285 37),(R Z7150 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3100⟩,⟨⟨Z489,(R (R Z4592 u42 42) u43 43),Z489,Z489⟩,⟨(R u27 Z1396 27),(R (R Z6549 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2537,(R Z7334 u88 88),Z2537,Z2537⟩,Z3262⟩,⟨⟨Z687,(R Z5071 u78 78),Z687,Z687⟩,⟨(R u91 Z1584 91),(R Z6831 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),(R (R Z7493 u85 85) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩,⟨⟨Z921,(R Z5415 u60 60),Z921,Z921⟩,⟨(R u101 Z1892 101),(R (R Z6982 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2869,(R (R Z7735 u34 34) u98 98),Z2869,Z2869⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R (R Z5507 u22 22) u60 60),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),Z7023,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2923 57),(R (R Z7763 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4322 u22 22),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6310 u34 34) u98 98),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2376 u112 112),(R (R Z7219 u85 85) u104 104),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3172⟩,⟨⟨(R u91 Z558 91),(R Z4712 u60 60),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1489,(R Z6614 u104 104),Z1489,Z1489⟩,⟨Z2594,(R Z7373 u104 104),Z2594,Z2594⟩,Z3303⟩,⟨⟨Z755,(R Z5115 u78 78),Z755,Z755⟩,⟨Z1636,Z6892,Z1636,Z1636⟩,⟨Z2796,(R (R (R Z7592 u34 34) u85 85) u98 98),Z2796,Z2796⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u12 12) u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z5978 u85 85),Z1019,Z1019⟩,⟨(R u48 Z2019 48),(R (R Z7085 u34 34) u98 98),(R u48 Z2019 48),(R u48 Z2019 48)⟩,⟨(R u121 Z2944 121),(R Z7806 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4388 u42 42),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1347,(R Z6414 u85 85),Z1347,Z1347⟩,⟨(R Z2430 u112 112),(R Z7266 u104 104),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3199⟩,⟨⟨Z624,(R (R (R Z4918 u12 12) u60 60) u78 78),Z624,Z624⟩,⟨Z1519,Z6728,Z1519,Z1519⟩,⟨Z2646,(R Z7428 u88 88),Z2646,Z2646⟩,Z3353⟩,⟨⟨Z777,(R (R Z5191 u60 60) u78 78),Z777,Z777⟩,⟨Z1765,(R (R Z6922 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2828,(R Z7637 u88 88),Z2828,Z2828⟩,Z3598⟩⟩,⟨⟨⟨Z88,(R (R Z4160 u43 43) u78 78),Z88,Z88⟩,⟨Z1138,(R (R Z6062 u34 34) u98 98),Z1138,Z1138⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7133 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2998⟩,⟨⟨(R u65 Z443 65),Z4490,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),Z6510,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u48 (R u44 Z2448 44) 48),Z7305,(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,Z3236⟩,⟨⟨Z675,(R (R Z4983 u12 12) u43 43),Z675,Z675⟩,⟨(R Z1550 u78 78),(R Z6785 u104 104),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2682,Z7458,Z2682,Z2682⟩,Z3413⟩,⟨⟨Z883,(R Z5349 u60 60),Z883,Z883⟩,⟨(R u36 Z1837 36),Z6943,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2855,(R Z7676 u88 88),Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z6154,Z1173,Z1173⟩,⟨(R u101 Z2304 101),Z7165,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,(R Z4614 u42 42),Z501,Z501⟩,⟨(R u91 Z1423 91),(R (R Z6555 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2563,Z7347,Z2563,Z2563⟩,(R u48 Z3267 48)⟩,⟨⟨Z691,(R Z5077 u78 78),Z691,Z691⟩,⟨(R u91 Z1591 91),(R (R Z6843 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),(R (R Z7522 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3491⟩,⟨⟨Z926,(R Z5420 u22 22),Z926,Z926⟩,⟨(R u101 Z1896 101),(R (R Z6992 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2873,(R (R Z7739 u34 34) u98 98),Z2873,Z2873⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4050 u12 12) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5581 u60 60),Z989,Z989⟩,⟨(R u37 Z1972 37),Z7044,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4336 u22 22) u42 42),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6358,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2380 u78 78),(R Z7232 u88 88),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3180⟩,⟨⟨Z596,(R Z4724 u60 60),Z596,Z596⟩,⟨(R Z1498 u85 85),(R Z6620 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2619,Z7383,Z2619,Z2619⟩,Z3312⟩,⟨⟨Z760,(R Z5127 u78 78),Z760,Z760⟩,⟨Z1648,(R Z6905 u88 88),Z1648,Z1648⟩,⟨Z2800,(R (R Z7597 u85 85) u104 104),Z2800,Z2800⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4112 u12 12) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R (R Z5990 u34 34) u98 98),Z1031,Z1031⟩,⟨(R u121 Z2100 121),(R (R Z7099 u85 85) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R Z7810 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4406,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1352,(R Z6434 u85 85),Z1352,Z1352⟩,⟨Z2434,(R Z7271 u104 104),Z2434,Z2434⟩,Z3203⟩,⟨⟨Z642,(R (R Z4928 u12 12) u42 42),Z642,Z642⟩,⟨Z1528,Z6742,Z1528,Z1528⟩,⟨Z2651,Z7441,Z2651,Z2651⟩,Z3373⟩,⟨⟨(R u72 Z808 72),(R Z5244 u60 60),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1813 u100 100),Z6927,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2833,(R (R (R Z7647 u34 34) u88 88) u98 98),Z2833,Z2833⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4180 u60 60) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z6070 u104 104),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,(R Z7137 u104 104),Z2214,Z2214⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨(R u91 Z1388 91),(R (R Z6536 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 (R u44 Z2452 44) 48),(R Z7321 u85 85),(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,Z3246⟩,⟨⟨Z679,(R (R (R Z5033 u12 12) u43 43) u60 60),Z679,Z679⟩,⟨(R u27 Z1558 27),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2691,(R Z7465 u104 104),Z2691,Z2691⟩,Z3443⟩,⟨⟨(R Z908 u22 22),(R Z5360 u60 60),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1881 37),(R Z6960 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2859,(R (R Z7692 u34 34) u98 98),Z2859,Z2859⟩,Z3780⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4292,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z6186 u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z7182,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z509,(R Z4646 u43 43),Z509,Z509⟩,⟨(R u91 Z1427 91),(R (R Z6562 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2568,(R (R Z7353 u34 34) u98 98),Z2568,Z2568⟩,(R u48 Z3274 48)⟩,⟨⟨Z724,(R (R Z5089 u22 22) u78 78),Z724,Z724⟩,⟨(R u91 Z1598 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2753,(R (R Z7528 u34 34) u98 98),Z2753,Z2753⟩,Z3512⟩,⟨⟨Z931,(R Z5432 u22 22),Z931,Z931⟩,⟨(R u101 Z1901 101),(R (R Z6997 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2877,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2877,Z2877⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R Z5460 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),(R Z7010 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2890,(R (R Z7755 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4305,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R Z6246 u88 88),Z1206,Z1206⟩,⟨Z2325,(R Z7194 u104 104),Z2325,Z2325⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z541 91),Z4688,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R Z6571 u104 104),Z1447,Z1447⟩,⟨Z2582,(R (R Z7359 u34 34) u98 98),Z2582,Z2582⟩,Z3291⟩,⟨⟨Z739,(R (R (R Z5099 u22 22) u60 60) u78 78),Z739,Z739⟩,⟨Z1620,(R Z6860 u104 104),Z1620,Z1620⟩,⟨Z2788,Z7554,Z2788,Z2788⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4056 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z5751 u60 60),Z1005,Z1005⟩,⟨(R u101 Z1997 101),(R Z7060 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2937 121),(R Z7775 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4356 u22 22),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1307,(R Z6372 u104 104),Z1307,Z1307⟩,⟨Z2420,(R (R Z7248 u34 34) u98 98),Z2420,Z2420⟩,Z3192⟩,⟨⟨Z612,(R (R Z4905 u12 12) u78 78),Z612,Z612⟩,⟨Z1504,Z6658,Z1504,Z1504⟩,⟨Z2630,(R Z7403 u104 104),Z2630,Z2630⟩,Z3319⟩,⟨⟨Z770,(R Z5146 u78 78),Z770,Z770⟩,⟨(R Z1657 u88 88),Z6911,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2805,(R (R Z7608 u85 85) u104 104),Z2805,Z2805⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4130 u22 22) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u88 88),Z6022,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2150,(R (R Z7118 u34 34) u98 98),Z2150,Z2150⟩,⟨(R u121 Z2976 121),(R Z7816 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z406,Z4428,Z406,Z406⟩,⟨Z1357,(R (R Z6462 u88 88) u104 104),Z1357,Z1357⟩,⟨(R u48 (R u44 Z2441 44) 48),Z7296,(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,Z3208⟩,⟨⟨(R Z666 u78 78),(R (R Z4949 u12 12) u60 60),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1537,(R Z6766 u85 85),Z1537,Z1537⟩,⟨(R u36 Z2663 36),(R (R Z7448 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3382⟩,⟨⟨Z830,Z5327,Z830,Z830⟩,⟨(R u36 Z1824 36),(R Z6933 u85 85),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2841,(R (R Z7652 u88 88) u104 104),Z2841,Z2841⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4194 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z6118 u85 85),Z1148,Z1148⟩,⟨Z2222,(R Z7147 u104 104),Z2222,Z2222⟩,Z3093⟩,⟨⟨(R Z484 u42 42),(R Z4544 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u91 Z1393 91),(R (R Z6545 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),(R Z7327 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3258⟩,⟨⟨Z684,(R (R Z5058 u22 22) u78 78),Z684,Z684⟩,⟨(R u27 Z1571 27),(R (R Z6821 u88 88) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2698 u100 100),Z7481,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3456⟩,⟨⟨Z916,Z5372,Z916,Z916⟩,⟨(R u101 Z1889 101),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2866,Z7702,Z2866,Z2866⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R (R Z5487 u22 22) u43 43),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),(R Z7014 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7760 u34 34) u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4314 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z6262 u104 104),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2354 u38 38) u42 42),(R (R Z7215 u85 85) u88 88),(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,Z3155⟩,⟨⟨(R u91 Z554 91),Z4704,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,(R Z6610 u104 104),Z1476,Z1476⟩,⟨(R Z2591 u98 98),Z7367,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3297⟩,⟨⟨Z752,(R (R Z5106 u42 42) u78 78),Z752,Z752⟩,⟨Z1629,Z6878,Z1629,Z1629⟩,⟨Z2793,(R (R (R Z7588 u34 34) u85 85) u98 98),Z2793,Z2793⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1013,(R Z5872 u60 60),Z1013,Z1013⟩,⟨(R Z2009 u104 104),(R (R Z7072 u34 34) u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2941 121),(R Z7803 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4372,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1331,(R (R Z6402 u85 85) u88 88),Z1331,Z1331⟩,⟨Z2427,(R (R Z7254 u34 34) u98 98),Z2427,Z2427⟩,Z3196⟩,⟨⟨(R Z616 u108 108),(R (R Z4909 u12 12) u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1512,Z6698,Z1512,Z1512⟩,⟨Z2642,(R Z7421 u85 85),Z2642,Z2642⟩,Z3341⟩,⟨⟨Z774,(R Z5186 u78 78),Z774,Z774⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6919 u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2815,(R Z7625 u85 85),Z2815,Z2815⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u22 22),Z6046,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2166 u108 108),(R (R (R Z7129 u34 34) u98 98) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z434 65),(R Z4460 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),(R (R Z6494 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u48 Z2445 48),Z7301,(R u48 Z2445 48),(R u48 Z2445 48)⟩,Z3219⟩,⟨⟨Z672,(R (R (R Z4963 u12 12) u22 22) u60 60),Z672,Z672⟩,⟨(R Z1547 u78 78),(R Z6771 u104 104),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2677,(R (R Z7452 u34 34) u98 98),Z2677,Z2677⟩,Z3388⟩,⟨⟨(R u65 Z866 65),Z5339,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u36 Z1828 36),Z6937,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2852,(R (R Z7663 u88 88) u104 104),Z2852,Z2852⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4230,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,Z6134,Z1152,Z1152⟩,⟨(R u37 Z2287 37),(R Z7151 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z495,(R Z4598 u42 42),Z495,Z495⟩,⟨(R u27 Z1399 27),(R (R Z6550 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,(R (R Z7335 u88 88) u104 104),Z2541,Z2541⟩,Z3263⟩,⟨⟨Z688,(R (R Z5073 u22 22) u78 78),Z688,Z688⟩,⟨(R u91 Z1585 91),(R (R Z6839 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2710 37),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3470⟩,⟨⟨Z922,(R Z5416 u60 60),Z922,Z922⟩,⟨(R u101 Z1893 101),Z6986,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2870,(R (R Z7736 u34 34) u98 98),Z2870,Z2870⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),Z5510,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z7025,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),(R (R Z7764 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z4326 u22 22),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z6318 u104 104),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2377 u78 78) u112 112),(R (R (R Z7228 u34 34) u88 88) u98 98),(R (R Z2377 u78 78) u112 112),(R (R Z2377 u78 78) u112 112)⟩,Z3173⟩,⟨⟨Z560,Z4716,Z560,Z560⟩,⟨(R Z1494 u85 85),(R Z6617 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2600,(R Z7374 u104 104),Z2600,Z2600⟩,Z3305⟩,⟨⟨Z757,(R Z5116 u78 78),Z757,Z757⟩,⟨Z1642,(R Z6893 u104 104),Z1642,Z1642⟩,⟨Z2797,(R (R (R Z7593 u34 34) u85 85) u98 98),Z2797,Z2797⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4098 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R Z5982 u88 88),Z1025,Z1025⟩,⟨Z2064,(R Z7087 u104 104),Z2064,Z2064⟩,⟨(R u121 Z2945 121),(R Z7807 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z381 72),Z4398,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1348,(R (R Z6418 u85 85) u104 104),Z1348,Z1348⟩,⟨(R Z2431 u112 112),(R Z7267 u104 104),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3200⟩,⟨⟨Z628,(R (R Z4920 u12 12) u78 78),Z628,Z628⟩,⟨(R Z1524 u22 22),Z6732,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2647,(R (R Z7434 u34 34) u98 98),Z2647,Z2647⟩,Z3355⟩,⟨⟨(R u48 Z781 48),Z5196,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R Z1791 u43 43),Z6923,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2829,(R (R (R Z7643 u34 34) u88 88) u98 98),Z2829,Z2829⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R (R Z6063 u34 34) u98 98),Z1139,Z1139⟩,⟨Z2207,(R (R Z7134 u34 34) u98 98),Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z447 65),Z4500,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),Z6512,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2449 48),(R (R Z7310 u34 34) u98 98),(R u48 Z2449 48),(R u48 Z2449 48)⟩,Z3239⟩,⟨⟨Z676,(R (R Z4993 u12 12) u42 42),Z676,Z676⟩,⟨(R Z1551 u78 78),(R (R Z6796 u34 34) u98 98),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2684,(R Z7462 u104 104),Z2684,Z2684⟩,Z3415⟩,⟨⟨Z898,Z5350,Z898,Z898⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6944,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2856,(R (R Z7688 u34 34) u98 98),Z2856,Z2856⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4272,Z141,Z141⟩,⟨Z1174,Z6162,Z1174,Z1174⟩,⟨(R u101 Z2307 101),Z7177,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z506 u78 78),(R Z4616 u42 42),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1424 91),(R (R Z6556 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2564 u34 34),Z7349,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3268⟩,⟨⟨Z692,(R (R Z5085 u60 60) u78 78),Z692,Z692⟩,⟨(R u91 Z1592 91),(R (R Z6844 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3493⟩,⟨⟨Z927,(R (R Z5422 u22 22) u42 42),Z927,Z927⟩,⟨(R u101 Z1897 101),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2874,(R (R Z7740 u34 34) u98 98),Z2874,Z2874⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4052 u12 12) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z5650 u60 60),Z995,Z995⟩,⟨(R u37 Z1973 37),(R Z7045 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),(R (R Z7768 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4346 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6362 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7236 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3181⟩,⟨⟨Z602,(R Z4726 u60 60),Z602,Z602⟩,⟨(R Z1499 u85 85),(R Z6621 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2621,Z7384,Z2621,Z2621⟩,(R Z3313 u112 112)⟩,⟨⟨Z761,(R (R Z5135 u60 60) u78 78),Z761,Z761⟩,⟨Z1651,Z6906,Z1651,Z1651⟩,⟨Z2801,(R Z7599 u85 85),Z2801,Z2801⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4114 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1035,(R (R Z5992 u34 34) u98 98),Z1035,Z1035⟩,⟨(R u121 Z2102 121),(R Z7102 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R Z7811 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4408,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1353,(R Z6442 u85 85),Z1353,Z1353⟩,⟨(R u48 (R u44 Z2436 44) 48),Z7279,(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,Z3204⟩,⟨⟨Z643,(R Z4932 u12 12),Z643,Z643⟩,⟨Z1530,(R Z6751 u85 85),Z1530,Z1530⟩,⟨Z2654,Z7442,Z2654,Z2654⟩,Z3375⟩,⟨⟨Z809,Z5264,Z809,Z809⟩,⟨(R Z1814 u100 100),Z6928,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2834,(R (R (R Z7648 u34 34) u88 88) u98 98),Z2834,Z2834⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4182 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z6071 u104 104),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z7139,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z480 u12 12),Z4532,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u91 Z1389 91),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 (R u44 Z2453 44) 48),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,Z3247⟩,⟨⟨Z680,(R (R Z5034 u12 12) u43 43),Z680,Z680⟩,⟨(R u27 Z1560 27),(R (R Z6810 u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2694 u100 100),(R Z7466 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3445⟩,⟨⟨Z910,Z5361,Z910,Z910⟩,⟨(R u37 Z1882 37),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2861,(R (R Z7693 u34 34) u98 98),Z2861,Z2861⟩,Z3783⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4300,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6190,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),Z7187,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z510 u78 78),Z4678,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1428 91),(R (R Z6564 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2571,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2571,Z2571⟩,(R u48 Z3278 48)⟩,⟨⟨Z726,(R (R Z5090 u22 22) u78 78),Z726,Z726⟩,⟨Z1603,Z6850,Z1603,Z1603⟩,⟨Z2764,(R (R Z7529 u34 34) u98 98),Z2764,Z2764⟩,Z3517⟩,⟨⟨Z932,(R Z5441 u22 22),Z932,Z932⟩,⟨(R u101 Z1902 101),(R (R Z6998 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2878,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2878,Z2878⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R (R Z5461 u22 22) u60 60),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),(R Z7011 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2896,(R (R Z7756 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4307,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1208,Z6250,Z1208,Z1208⟩,⟨Z2329,Z7196,Z2329,Z2329⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z544 91),Z4690,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1455,Z6578,Z1455,Z1455⟩,⟨Z2585,(R (R Z7360 u34 34) u98 98),Z2585,Z2585⟩,Z3292⟩,⟨⟨Z747,(R (R Z5100 u22 22) u78 78),Z747,Z747⟩,⟨Z1621,(R Z6861 u104 104),Z1621,Z1621⟩,⟨Z2790,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),Z2790,Z2790⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4060 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,(R Z5857 u60 60),Z1008,Z1008⟩,⟨(R u101 Z1998 101),Z7062,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),Z7788,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4360 u22 22) u60 60),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1324,Z6378,Z1324,Z1324⟩,⟨Z2421,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2421,Z2421⟩,Z3193⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4906 u12 12) u22 22) u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1506,Z6666,Z1506,Z1506⟩,⟨Z2632,(R Z7412 u85 85),Z2632,Z2632⟩,Z3321⟩,⟨⟨Z771,(R (R (R Z5162 u42 42) u60 60) u78 78),Z771,Z771⟩,⟨(R Z1658 u88 88),Z6913,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2806,(R (R Z7609 u85 85) u104 104),Z2806,Z2806⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4132 u22 22) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z6026,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2162,Z7119,Z2162,Z2162⟩,⟨(R u121 Z2977 121),(R Z7817 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4436 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1377 27),(R Z6470 u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u48 (R u44 Z2442 44) 48),(R (R Z7297 u34 34) u98 98),(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,Z3209⟩,⟨⟨(R Z668 u78 78),(R (R Z4954 u12 12) u22 22),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1539,(R Z6767 u88 88),Z1539,Z1539⟩,⟨(R u36 Z2666 36),(R (R Z7449 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3384⟩,⟨⟨(R u1 Z836 1),Z5328,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u36 Z1825 36),(R Z6934 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2845,(R Z7654 u88 88),Z2845,Z2845⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4198,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R Z6122 u88 88),Z1149,Z1149⟩,⟨Z2276,(R Z7148 u104 104),Z2276,Z2276⟩,Z3096⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4548,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1394,(R (R Z6546 u34 34) u98 98),Z1394,Z1394⟩,⟨(R u121 Z2523 121),(R Z7332 u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3259⟩,⟨⟨Z685,(R Z5059 u78 78),Z685,Z685⟩,⟨(R u27 Z1572 27),(R Z6823 u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2699 u100 100),Z7485,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3463⟩,⟨⟨Z918,(R Z5405 u60 60),Z918,Z918⟩,⟨(R u101 Z1890 101),(R (R Z6974 u88 88) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2867,Z7719,Z2867,Z2867⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R (R Z5503 u22 22) u60 60),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1960 37),(R Z7015 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7761 u34 34) u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z247,(R Z4316 u22 22),Z247,Z247⟩,⟨(R Z1223 u22 22),Z6294,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2361,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2361,Z2361⟩,Z3158⟩,⟨⟨(R u91 Z555 91),Z4708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1477,(R Z6611 u104 104),Z1477,Z1477⟩,⟨(R Z2592 u98 98),(R Z7371 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3299⟩,⟨⟨Z753,(R Z5111 u78 78),Z753,Z753⟩,⟨Z1631,Z6881,Z1631,Z1631⟩,⟨Z2794,(R (R (R (R Z7589 u34 34) u85 85) u98 98) u104 104),Z2794,Z2794⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4088 u12 12) u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1014,Z5958,Z1014,Z1014⟩,⟨(R u48 (R u36 Z2016 36) 48),(R Z7074 u104 104),(R u48 (R u36 Z2016 36) 48),(R u48 (R u36 Z2016 36) 48)⟩,⟨(R u121 Z2942 121),(R Z7804 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4376,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1344,(R (R (R Z6410 u34 34) u85 85) u98 98),Z1344,Z1344⟩,⟨Z2428,(R Z7257 u104 104),Z2428,Z2428⟩,Z3197⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4913 u12 12) u43 43) u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1513,(R (R Z6721 u34 34) u98 98),Z1513,Z1513⟩,⟨Z2644,(R (R (R Z7424 u34 34) u88 88) u98 98),Z2644,Z2644⟩,Z3351⟩,⟨⟨Z775,(R (R Z5187 u60 60) u78 78),Z775,Z775⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6920 u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,(R Z7629 u85 85),Z2824,Z2824⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4148 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1066 u22 22),(R Z6054 u88 88),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7131 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z437 65),Z4464,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),(R (R Z6496 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 (R u44 Z2446 44) 48),Z7303,(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,Z3233⟩,⟨⟨Z673,(R Z4975 u12 12),Z673,Z673⟩,⟨Z1548,Z6776,Z1548,Z1548⟩,⟨Z2678,(R Z7453 u104 104),Z2678,Z2678⟩,Z3390⟩,⟨⟨(R u65 Z872 65),Z5340,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6938 u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2853,(R Z7673 u88 88),Z2853,Z2853⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4254 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z6138 u104 104),Z1158,Z1158⟩,⟨(R u37 Z2290 37),Z7158,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3102 u108 108)⟩,⟨⟨Z499,(R Z4608 u42 42),Z499,Z499⟩,⟨(R u91 Z1421 91),(R (R Z6553 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2554,(R Z7337 u88 88),Z2554,Z2554⟩,Z3264⟩,⟨⟨Z689,(R Z5075 u78 78),Z689,Z689⟩,⟨(R u91 Z1586 91),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2716 37),(R (R Z7504 u88 88) u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3472⟩,⟨⟨Z924,(R Z5418 u22 22),Z924,Z924⟩,⟨(R u101 Z1894 101),Z6988,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2871,(R (R Z7737 u34 34) u98 98),Z2871,Z2871⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),Z5521,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z7026,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4328 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,(R Z6320 u104 104),Z1254,Z1254⟩,⟨(R (R Z2378 u78 78) u112 112),(R Z7229 u88 88),(R (R Z2378 u78 78) u112 112),(R (R Z2378 u78 78) u112 112)⟩,Z3174⟩,⟨⟨Z592,Z4720,Z592,Z592⟩,⟨(R Z1495 u85 85),(R Z6618 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2616,(R Z7375 u104 104),Z2616,Z2616⟩,Z3308⟩,⟨⟨Z758,(R (R Z5124 u60 60) u78 78),Z758,Z758⟩,⟨Z1644,Z6901,Z1644,Z1644⟩,⟨Z2798,(R (R (R Z7595 u34 34) u85 85) u98 98),Z2798,Z2798⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4100 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,Z5986,Z1029,Z1029⟩,⟨(R u121 Z2093 121),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R Z7808 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z384 72),Z4400,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1350,(R Z6426 u85 85),Z1350,Z1350⟩,⟨(R Z2432 u112 112),(R Z7269 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3201⟩,⟨⟨Z639,(R Z4921 u12 12),Z639,Z639⟩,⟨(R Z1526 u22 22),(R (R Z6738 u34 34) u98 98),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2648,Z7438,Z2648,Z2648⟩,Z3357⟩,⟨⟨(R u48 Z787 48),(R Z5208 u22 22),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1811,(R Z6924 u104 104),Z1811,Z1811⟩,⟨Z2830,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z2830,Z2830⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4176 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z6064 u34 34) u98 98),Z1140,Z1140⟩,⟨Z2209,(R (R Z7135 u34 34) u98 98),Z2209,Z2209⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),(R Z4520 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),Z6526,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u48 Z2450 48),Z7311,(R u48 Z2450 48),(R u48 Z2450 48)⟩,Z3240⟩,⟨⟨Z677,(R (R Z4999 u12 12) u60 60),Z677,Z677⟩,⟨(R Z1552 u78 78),(R Z6798 u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2686,(R Z7463 u104 104),Z2686,Z2686⟩,Z3417⟩,⟨⟨(R Z904 u22 22),Z5351,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1879 37),(R (R Z6949 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,(R (R (R Z7689 u34 34) u98 98) u104 104),Z2857,Z2857⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4280 u42 42),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1193,Z6170,Z1193,Z1193⟩,⟨(R u101 Z2310 101),(R (R Z7178 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z507 u78 78),(R Z4620 u42 42),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1425 91),(R (R Z6558 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2565 u34 34),Z7350,(R Z2565 u34 34),(R Z2565 u34 34)⟩,(R u48 Z3272 48)⟩,⟨⟨Z694,(R Z5086 u78 78),Z694,Z694⟩,⟨(R u91 Z1596 91),(R (R Z6845 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2738 101),(R (R Z7525 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3495⟩,⟨⟨Z929,(R Z5427 u22 22),Z929,Z929⟩,⟨(R u101 Z1898 101),(R (R Z6995 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2875,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2875,Z2875⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4053 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R Z5702 u60 60),Z1000,Z1000⟩,⟨(R u37 Z1974 37),Z7048,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),(R Z7770 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z300,(R Z4348 u22 22),Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6364 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,(R (R Z7238 u34 34) u98 98),Z2382,Z2382⟩,Z3186⟩,⟨⟨Z603,(R Z4728 u60 60),Z603,Z603⟩,⟨Z1500,(R Z6622 u104 104),Z1500,Z1500⟩,⟨Z2623,Z7387,Z2623,Z2623⟩,(R Z3314 u112 112)⟩,⟨⟨Z764,(R Z5136 u78 78),Z764,Z764⟩,⟨(R Z1653 u88 88),(R (R Z6907 u34 34) u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2802,(R Z7600 u85 85),Z2802,Z2802⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z5994,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2106 121),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R Z7812 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4412 u60 60),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1354,(R (R (R Z6454 u34 34) u88 88) u98 98),Z1354,Z1354⟩,⟨(R u48 Z2437 48),Z7282,(R u48 Z2437 48),(R u48 Z2437 48)⟩,Z3205⟩,⟨⟨Z644,(R (R Z4934 u12 12) u60 60),Z644,Z644⟩,⟨Z1531,(R Z6756 u104 104),Z1531,Z1531⟩,⟨(R u36 Z2657 36),(R (R Z7444 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3376⟩,⟨⟨(R u72 Z811 72),(R Z5313 u22 22),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1815 u100 100),Z6929,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2837,(R (R (R Z7649 u34 34) u88 88) u98 98),Z2837,Z2837⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4184 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6078,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z7140,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4536,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u91 Z1390 91),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u48 (R u44 Z2454 44) 48),(R Z7323 u85 85),(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,Z3251⟩,⟨⟨Z681,(R (R Z5044 u12 12) u60 60),Z681,Z681⟩,⟨(R u27 Z1564 27),(R Z6812 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2695,(R Z7467 u104 104),Z2695,Z2695⟩,Z3446⟩,⟨⟨Z911,Z5362,Z911,Z911⟩,⟨(R u37 Z1883 37),(R (R Z6963 u85 85) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2862,(R (R Z7694 u34 34) u98 98),Z2862,Z2862⟩,Z3784⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4301 u60 60),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6194 u34 34) u98 98),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2317 101),Z7191,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z511 u78 78),(R Z4682 u60 60),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1429 91),(R (R Z6566 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,(R (R Z7356 u34 34) u98 98),Z2574,Z2574⟩,Z3279⟩,⟨⟨Z728,(R (R Z5091 u22 22) u78 78),Z728,Z728⟩,⟨Z1606,(R Z6857 u104 104),Z1606,Z1606⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7541 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3519⟩,⟨⟨Z933,(R Z5443 u22 22),Z933,Z933⟩,⟨(R u101 Z1903 101),(R (R Z6999 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2879,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2879,Z2879⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z954 27),(R (R Z5477 u22 22) u42 42),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z7012 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7757 u34 34) u98 98),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4308,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1210,(R (R Z6254 u34 34) u98 98),Z1210,Z1210⟩,⟨(R u48 Z2333 48),(R (R Z7205 u34 34) u98 98),(R u48 Z2333 48),(R u48 Z2333 48)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z548 91),Z4696,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1469,Z6586,Z1469,Z1469⟩,⟨(R Z2588 u98 98),(R (R Z7361 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3294⟩,⟨⟨Z749,(R (R Z5101 u22 22) u78 78),Z749,Z749⟩,⟨Z1622,(R Z6862 u104 104),Z1622,Z1622⟩,⟨Z2791,(R (R (R Z7570 u85 85) u88 88) u104 104),Z2791,Z2791⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4064 u12 12) u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1011,(R Z5869 u60 60),Z1011,Z1011⟩,⟨(R u101 Z1999 101),Z7063,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),Z7794,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z326,(R Z4364 u22 22),Z326,Z326⟩,⟨Z1329,Z6382,Z1329,Z1329⟩,⟨Z2424,(R (R Z7251 u34 34) u98 98),Z2424,Z2424⟩,Z3194⟩,⟨⟨(R Z614 u108 108),(R (R Z4907 u12 12) u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,Z6670,Z1507,Z1507⟩,⟨Z2639,(R (R (R Z7413 u34 34) u85 85) u98 98),Z2639,Z2639⟩,Z3326⟩,⟨⟨Z772,(R (R Z5180 u60 60) u78 78),Z772,Z772⟩,⟨Z1659,Z6916,Z1659,Z1659⟩,⟨Z2811,(R (R Z7610 u85 85) u104 104),Z2811,Z2811⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,Z6030,Z1053,Z1053⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7120 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7836,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4446,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1378 91),(R Z6474 u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2443 48),Z7298,(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3210⟩,⟨⟨(R Z669 u78 78),(R (R Z4955 u12 12) u22 22),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1541,(R (R Z6769 u34 34) u98 98),Z1541,Z1541⟩,⟨Z2674,(R (R Z7450 u34 34) u98 98),Z2674,Z2674⟩,Z3385⟩,⟨⟨(R u1 Z849 1),Z5329,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6935,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2847,(R (R Z7661 u88 88) u104 104),Z2847,Z2847⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R (R Z6130 u34 34) u98 98),Z1150,Z1150⟩,⟨(R u37 Z2278 37),(R Z7149 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z488,Z4552,Z488,Z488⟩,⟨(R u27 Z1395 27),(R (R Z6547 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3260⟩,⟨⟨Z686,(R (R Z5070 u60 60) u78 78),Z686,Z686⟩,⟨(R u91 Z1580 91),(R (R Z6829 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,(R (R (R Z7491 u34 34) u85 85) u98 98),Z2700,Z2700⟩,Z3465⟩,⟨⟨Z920,(R Z5412 u60 60),Z920,Z920⟩,⟨(R u101 Z1891 101),(R Z6976 u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2868,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2868,Z2868⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z5506 u22 22) u60 60),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),Z7022,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2916 57),(R (R Z7762 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4320 u22 22),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6309 u34 34) u98 98),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2372,(R Z7218 u85 85),Z2372,Z2372⟩,Z3169⟩,⟨⟨(R u91 Z557 91),(R Z4710 u60 60),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,(R Z6612 u104 104),Z1483,Z1483⟩,⟨(R Z2593 u98 98),(R Z7372 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3301⟩,⟨⟨Z754,(R (R Z5112 u60 60) u78 78),Z754,Z754⟩,⟨Z1635,(R (R Z6891 u34 34) u98 98),Z1635,Z1635⟩,⟨Z2795,(R (R (R Z7591 u34 34) u85 85) u98 98),Z2795,Z2795⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4090 u12 12) u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5962,Z1018,Z1018⟩,⟨(R u36 Z2017 36),Z7080,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u121 Z2943 121),(R Z7805 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z352,Z4380,Z352,Z352⟩,⟨Z1345,(R (R (R Z6412 u34 34) u85 85) u98 98),Z1345,Z1345⟩,⟨(R Z2429 u112 112),Z7262,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3198⟩,⟨⟨Z621,(R (R Z4916 u12 12) u78 78),Z621,Z621⟩,⟨Z1516,(R Z6723 u104 104),Z1516,Z1516⟩,⟨Z2645,(R (R Z7426 u88 88) u104 104),Z2645,Z2645⟩,Z3352⟩,⟨⟨Z776,(R (R Z5190 u60 60) u78 78),Z776,Z776⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6921,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2827,(R (R (R Z7633 u34 34) u88 88) u98 98),Z2827,Z2827⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4154 u42 42) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u22 22),(R (R Z6061 u34 34) u98 98),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2168 u98 98),(R (R Z7132 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z441 65),Z4472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),Z6498,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u48 (R u44 Z2447 44) 48),Z7304,(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,Z3234⟩,⟨⟨Z674,(R Z4977 u12 12),Z674,Z674⟩,⟨(R Z1549 u78 78),(R (R Z6783 u34 34) u98 98),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2680,Z7455,Z2680,Z2680⟩,Z3412⟩,⟨⟨(R Z878 u85 85),Z5341,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6940,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2854,(R Z7675 u88 88),Z2854,Z2854⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1164,(R Z6140 u104 104),Z1164,Z1164⟩,⟨(R u37 Z2291 37),Z7160,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z500,(R (R Z4612 u42 42) u60 60),Z500,Z500⟩,⟨(R u91 Z1422 91),(R (R Z6554 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2562 u34 34),(R (R Z7343 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3266⟩,⟨⟨Z690,(R Z5076 u78 78),Z690,Z690⟩,⟨(R u91 Z1590 91),(R (R Z6842 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),(R (R Z7512 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3489⟩,⟨⟨Z925,(R Z5419 u22 22),Z925,Z925⟩,⟨(R u101 Z1895 101),Z6990,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2872,(R (R Z7738 u34 34) u98 98),Z2872,Z2872⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z5536,Z985,Z985⟩,⟨(R u37 Z1971 37),(R (R Z7043 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),(R (R Z7766 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4334 u22 22) u42 42),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6354 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2379 u78 78) u112 112),(R (R Z7230 u88 88) u104 104),(R (R Z2379 u78 78) u112 112),(R (R Z2379 u78 78) u112 112)⟩,Z3178⟩,⟨⟨Z593,(R Z4722 u60 60),Z593,Z593⟩,⟨Z1496,(R Z6619 u104 104),Z1496,Z1496⟩,⟨Z2618,(R Z7376 u104 104),Z2618,Z2618⟩,(R Z3311 u112 112)⟩,⟨⟨Z759,(R Z5125 u78 78),Z759,Z759⟩,⟨Z1645,Z6902,Z1645,Z1645⟩,⟨Z2799,(R (R (R Z7596 u34 34) u85 85) u98 98),Z2799,Z2799⟩,Z3564⟩⟩,⟨⟨⟨Z35,(R Z4108 u12 12),Z35,Z35⟩,⟨Z1030,(R (R Z5989 u34 34) u98 98),Z1030,Z1030⟩,⟨(R u121 Z2096 121),(R Z7098 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R Z7809 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z390 72),Z4404,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1351,(R Z6430 u85 85),Z1351,Z1351⟩,⟨(R Z2433 u112 112),(R Z7270 u104 104),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3202⟩,⟨⟨Z640,(R Z4923 u12 12),Z640,Z640⟩,⟨Z1527,(R Z6740 u104 104),Z1527,Z1527⟩,⟨(R u36 Z2650 36),Z7440,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3372⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R (R Z5214 u22 22) u43 43),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R Z1812 u100 100),Z6926,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2831,(R (R (R Z7646 u34 34) u88 88) u98 98),Z2831,Z2831⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4178 u60 60) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z6066,Z1141,Z1141⟩,⟨Z2211,(R (R Z7136 u34 34) u98 98),Z2211,Z2211⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z455,(R Z4524 u43 43),Z455,Z455⟩,⟨(R u91 Z1387 91),(R (R Z6534 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2451 48),(R Z7312 u104 104),(R u48 Z2451 48),(R u48 Z2451 48)⟩,Z3245⟩,⟨⟨Z678,(R (R (R Z5026 u12 12) u42 42) u60 60),Z678,Z678⟩,⟨(R u27 Z1554 27),Z6800,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,(R Z7464 u104 104),Z2688,Z2688⟩,Z3441⟩,⟨⟨(R Z906 u22 22),Z5352,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1880 37),(R Z6951 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,(R (R Z7691 u34 34) u98 98),Z2858,Z2858⟩,Z3776⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4290,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1194,Z6178,Z1194,Z1194⟩,⟨(R u101 Z2311 101),(R Z7180 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z508 u78 78),(R (R Z4640 u43 43) u60 60),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1426 91),(R (R Z6560 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2567 u34 34),Z7351,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3273⟩,⟨⟨Z697,(R (R Z5088 u22 22) u78 78),Z697,Z697⟩,⟨(R u91 Z1597 91),(R (R Z6846 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2740 101),(R (R Z7527 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3510⟩,⟨⟨Z930,(R Z5431 u22 22),Z930,Z930⟩,⟨(R u101 Z1899 101),(R (R Z6996 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2876,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2876,Z2876⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4054 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R Z5747 u60 60),Z1001,Z1001⟩,⟨(R u101 Z1995 101),(R (R Z7058 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),(R Z7773 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4352 u22 22),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u48 Z2392 48),Z7242,(R u48 Z2392 48),(R u48 Z2392 48)⟩,Z3187⟩,⟨⟨Z605,Z4732,Z605,Z605⟩,⟨Z1501,(R Z6623 u104 104),Z1501,Z1501⟩,⟨Z2626,Z7394,Z2626,Z2626⟩,(R Z3315 u112 112)⟩,⟨⟨Z765,(R Z5144 u78 78),Z765,Z765⟩,⟨(R Z1654 u88 88),Z6908,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2803,(R (R Z7606 u85 85) u104 104),Z2803,Z2803⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),(R Z5998 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2109 121),(R (R Z7110 u88 88) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2974 121),(R Z7814 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4416,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1355,(R (R (R Z6456 u34 34) u88 88) u98 98),Z1355,Z1355⟩,⟨(R u48 Z2439 48),(R Z7294 u85 85),(R u48 Z2439 48),(R u48 Z2439 48)⟩,Z3206⟩,⟨⟨Z663,(R Z4935 u12 12),Z663,Z663⟩,⟨Z1533,Z6763,Z1533,Z1533⟩,⟨(R u36 Z2659 36),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3378⟩,⟨⟨(R u72 Z820 72),(R Z5315 u22 22),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1817,Z6930,Z1817,Z1817⟩,⟨Z2839,(R (R (R Z7650 u34 34) u88 88) u98 98),Z2839,Z2839⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4186 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z6102,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z7143,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3089⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4540,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u91 Z1391 91),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2455 48),(R (R Z7324 u85 85) u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3252⟩,⟨⟨Z682,(R (R Z5048 u12 12) u60 60),Z682,Z682⟩,⟨(R u27 Z1565 27),(R Z6815 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2696 u100 100),Z7474,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3447⟩,⟨⟨Z913,(R Z5370 u60 60),Z913,Z913⟩,⟨(R u37 Z1885 37),(R Z6965 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2863,(R (R Z7695 u34 34) u98 98),Z2863,Z2863⟩,Z3786⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4303 u60 60),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1198 u85 85) u88 88),Z6226,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),(R (R Z7192 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z512,(R Z4684 u60 60),Z512,Z512⟩,⟨(R u91 Z1430 91),(R Z6569 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2578,(R (R Z7357 u34 34) u98 98),Z2578,Z2578⟩,(R u48 Z3280 48)⟩,⟨⟨Z733,(R (R (R Z5093 u22 22) u42 42) u78 78),Z733,Z733⟩,⟨Z1608,(R Z6858 u104 104),Z1608,Z1608⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7543 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3521⟩,⟨⟨Z934,(R Z5450 u22 22),Z934,Z934⟩,⟨(R u101 Z1904 101),(R (R Z7000 u34 34) u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2886,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2886,Z2886⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28332 ok28332)
