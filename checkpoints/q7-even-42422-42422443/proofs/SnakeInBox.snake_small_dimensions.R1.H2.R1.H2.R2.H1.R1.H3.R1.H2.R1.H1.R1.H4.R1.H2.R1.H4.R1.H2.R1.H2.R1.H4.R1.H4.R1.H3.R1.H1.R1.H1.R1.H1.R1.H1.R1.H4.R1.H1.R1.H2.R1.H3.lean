import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751857) (lf 1071953475720052784) (lf 57349)) (node (lf 15369412771) (lf 1026927929907249210) (lf 15369412771) (lf 15369412771)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 999873890375827464) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112161730035853) (lf 3359031) (lf 1062977062656868420) (lf 112161730035853)) (node (lf 4094009357) (lf 116558702215196) (lf 4094009357) (lf 4094009357)) (node (lf 7047094281) (lf 135799081926668) (lf 7047094281) (lf 7047094281)) (node (lf 8855504637150434525356) (lf 108861046964236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428900450345598996) (lf 3342701) (lf 130857453863016) (lf 10330428900450345598996)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 12013142084) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 990869989521752078) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636831121423) (lf 1134990677303123992) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845873339) (lf 1080980469271134236) (lf 16845873339) (lf 16845873339)) (node (lf 1144036915530088606) (lf 8117197971152999383048) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768221) (lf 8707655924293503942688) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335443) (lf 3252619) (lf 990895278289092668) (lf 1335443)) (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 1117024664016584800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803301) (lf 8707908112678497615880) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 3178821) (lf 130855172161606) (lf 14161191059)) (node (lf 130304812884109) (lf 94569274638376) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 135799216144398) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 127552744914956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14698143901) (lf 3424633) (lf 14698143901) (lf 14698143901)) (node (lf 12416622741) (lf 138553901154406) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605853) (lf 13289021510) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443416757) (lf 8781650056275731136526) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579351) (lf 954870333990141982) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311925) (lf 9298275991627431346204) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 6936642379230459625480) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 108862389141536) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1220741) (lf 3195157) (lf 129754989428796) (lf 1220741)) (node (lf 31339370061833) (lf 1135030264486920288) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695649) (lf 806241099449761800) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 99516071190675) (lf 3490133) (lf 9445804931310846591046) (lf 99516071190675)) (node (lf 131403519221903) (lf 16107536428) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1112492472791433248) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 720654011073822734) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537319477261) (lf 3506559) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 120958292295760) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905641238713) (lf 81369229721620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 53330676293657) (lf 1035935127954047016) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 6862999537914772619308) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745918533) (lf 8707583853505326350344) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578824415) (lf 129753110380576) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2751668233) (lf 3457321) (lf 129749620490308) (lf 2751668233)) (node (lf 15637749897) (lf 1144052856904466556) (lf 15637749897) (lf 15637749897)) (node (lf 6912925767) (lf 1062947927477813256) (lf 6912925767) (lf 6912925767)) (node (lf 132507057873069) (lf 8707655913298387664908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838675991) (lf 3514795) (lf 1062977062656868432) (lf 5838675991)) (node (lf 1369129474381430828) (lf 123157382692916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134155184283796) (lf 98418102501424) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056437) (lf 78070694838286) (lf 2056437) (lf 2056437))) (node (node (lf 12684861581) (lf 15033983072) (lf 12684861581) (lf 12684861581)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 17181335680) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 999880487445594132) (lf 16980598971) (lf 16980598971))) (node (node (lf 864779649745649816) (lf 1026927929101942830) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 1135039059036438572) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214782563847118798886) (lf 9127362568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590849) (lf 990888681219326000) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 155655) (lf 141304224686273) (lf 129754184122416) (lf 155655)) (node (lf 12148088965) (lf 1144021520219095098) (lf 12148088965) (lf 12148088965)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 1152996279988125704) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1216014782356905990) (lf 3506487) (lf 1153052355081388100) (lf 1216014782356905990)) (node (lf 59927477755949) (lf 16107405340) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972610) (lf 1112510063635562508) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 3285391) (lf 140753461313646) (lf 88520954912905)) (node (lf 417811) (lf 123159664394326) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 120958292295748) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 1071934784022380558) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550765582) (lf 878296495806578716) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 8412724189696705167388) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 9445363544462503018504) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067049149) (lf 8117414157129253093408) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1153024867290349628) (lf 1089541)) (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744829) (lf 9150621013826612281444) (lf 141300197744829) (lf 141300197744829)) (node (lf 1117024664621465828) (lf 639588117464072204) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3293509) (lf 8707854103567829532742) (lf 1220629)) (node (lf 3288719375) (lf 16107503656) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 1044933529370951694) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 8191345237617185357836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550660243) (lf 3539321) (lf 12550660243) (lf 12550660243)) (node (lf 16443154581) (lf 138555109113976) (lf 16443154581) (lf 16443154581)) (node (lf 68725718556701) (lf 1044943977214443590) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 7305631310497920057364) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 1116999920575774750) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 9150539910550412492830) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589668512) (lf 81372987424776) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872510601273245884) (lf 8781541979780278698016) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 108857020432452) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 1117018065000661092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933595545760) (lf 891787497708085256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943843) (lf 6936696424625011425292) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3178845) (lf 15838576720) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 98967723868206) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 98417028759584) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 792711604306575374) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51129237020685) (lf 13087506460) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023591) (lf 8412471988117571960860) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 135804584968272) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 1044916484390289428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225560) (lf 1144021519011135528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 7084387488397454164012) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604255219359170628) (lf 792708306576998408) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881521099734106302) (lf 8781641058972081029152) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92368171745412) (lf 3309867) (lf 14898937924) (lf 92368171745412)) (node (lf 128105521160329) (lf 98966247473176) (lf 128105521160329) (lf 128105521160329)) (node (lf 117661100425350) (lf 806222408020246540) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104396091621) (lf 8117414146134136815628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893319) (lf 3457381) (lf 1153051255569743952) (lf 10268893319)) (node (lf 132503030849705) (lf 116560715481146) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419007622332438) (lf 990890336124108848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 1044913185855406094) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 1966275) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526441) (lf 1080962877084827676) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 1062971569863491678) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846250171) (lf 120956211920916) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079192) (lf 1144021519413788718) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 1117024660661141550) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 1071931485487398920) (lf 128108608643271) (lf 128108608643271)) (node (lf 14167680482238421270592) (lf 1071953475719954480) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 8560280138883256778800) (lf 548899)) (node (lf 15369412781) (lf 1026927930309902400) (lf 15369412781) (lf 15369412781)) (node (lf 70922862567473) (lf 9298167925027583557696) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047258153) (lf 129751499767816) (lf 7047258153) (lf 7047258153))) (node (node (lf 10604372102) (lf 3277117) (lf 1044943972181082182) (lf 10604372102)) (node (lf 11879686285) (lf 95668115193886) (lf 11879686285) (lf 11879686285)) (node (lf 1794243) (lf 1071955127001006092) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182190) (lf 990868890010124300) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 9445732885811436437596) (lf 6789122479188201341064)) (node (lf 1466515) (lf 136354475212896) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 127555362160708) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 127552879132686) (lf 16712114405) (lf 16712114405))) (node (node (lf 12819112095) (lf 1008913529384468508) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504365) (lf 8486529180390187106332) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 7305550239107557474312) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653533) (lf 10737975328) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 8560181066288524214332) (lf 1409392645)) (node (lf 15503532199) (lf 131955758227542) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 1144050660901109880) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664621465768) (lf 8117206980551277395980) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 46732801187861) (lf 3260747) (lf 8707863110767084290118) (lf 46732801187861)) (node (lf 61026184060943) (lf 95669054717996) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 98416223354900) (lf 6375989263) (lf 6375989263)) (node (lf 1144046262788374702) (lf 8707863078881247084556) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 119857371906194) (lf 3391869) (lf 119857371906194) (lf 119857371906194)) (node (lf 1515699) (lf 7822122132363240767512) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 1112519963132674118) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023655) (lf 792714902841458708) (lf 2023655) (lf 2023655))) (node (node (lf 18144022470681) (lf 878297596123529256) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 8486529186987256873000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789603) (lf 6936696422425988169736) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 999887084515360800) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 1044943972181000260) (lf 11208302727)) (node (lf 97318121824393) (lf 1117019164512288870) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 98415418146824) (lf 565315) (lf 565315)) (node (lf 68726792478821) (lf 87970325725196) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 1044956066809086032) (lf 6641530511650192507012)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879364) (lf 1044933530578911264) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731804336) (lf 8117360104038119899150) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10478164998020239958036) (lf 13087637548) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 135805524607056) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 891794095449096212) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 131952938606636) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 9150449846254446313516) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 846751501300236296) (lf 15906676963) (lf 15906676963)) (node (lf 2105473) (lf 9445732852826087604256) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3309873) (lf 17180917828) (lf 1155085)) (node (lf 1342130966160048162) (lf 138548666662936) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7047012421) (lf 806241099718197260) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091565) (lf 9395798028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546503) (lf 3424615) (lf 129757136912476) (lf 10671546503)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 103366106054716) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 891790796914212878) (lf 2056371) (lf 2056371))) (node (node (lf 121508719763613) (lf 878294296514854936) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622825) (lf 8265006121918684200988) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 5460866824533992112136) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 8560280123490093989908) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 811043) (lf 1008913530995081268) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 8117459179931387346952) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002337) (lf 8191246178216592326704) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 8707863098672456384560) (lf 1597573)) (node (lf 1026915284316078212) (lf 1135014321366990912) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 96716463925156082222497824) (lf 1117024661869101120) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608659625) (lf 8781641045777941495816) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3408193) (lf 120959567364166) (lf 1204243)) (node (lf 130304007577741) (lf 125354929586206) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 98415820701710) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090855) (lf 1071933684510752780) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 828750302635278472) (lf 3539315) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337364) (lf 136354743648356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056411) (lf 135805658841156) (lf 2056411) (lf 2056411)) (node (lf 16980549845) (lf 8191345238716696985614) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 1116999920441557020) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 9150620974244193681436) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 8559928836122088685576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527037) (lf 1062937480237973536) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 12617121852) (lf 10000343173)) (node (lf 15503581351) (lf 1026943873429831776) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 806222407751811080) (lf 141300197728433) (lf 141300197728433)) (node (lf 8255283307) (lf 666609715228344332) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840614172431630340) (lf 3211601) (lf 8781695123058330501190) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 116559775957036) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 12013699092) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 8117234003248553295886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 9297933715856727310360) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 1466448) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 7305757411287486660628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528793625) (lf 954870334661230632) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 9150620980841263448104) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 87970057289736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985951) (lf 1153009474127659040) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355835527) (lf 3326241) (lf 655428) (lf 13355835527)) (node (lf 11879653513) (lf 138554572824700) (lf 11879653513) (lf 11879653513)) (node (lf 1859779) (lf 990890333439754248) (lf 1859779) (lf 1859779)) (node (lf 13429788191944845590572) (lf 792710505600253964) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 1044957166320730192) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 138550143057966) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960574963860) (lf 846775148047990832) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007715) (lf 7305757407988951777294) (lf 1007715) (lf 1007715))) (node (node (lf 14832378013) (lf 13087752250) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 15570722920) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8781541973183208931348) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677893785) (lf 1144021519279570988) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 9298113870836938735660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443613413) (lf 8560136001704948105224) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808609) (lf 8707709976285125509168) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1206988891270258692) (lf 3424565) (lf 1071977664975962180) (lf 1206988891270258692)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 7047012361) (lf 135799081828364) (lf 7047012361) (lf 7047012361)) (node (lf 130307497500845) (lf 1062926485121695756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 3195245) (lf 129757271130206) (lf 1253401)) (node (lf 1080961229026328744) (lf 16107700288) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108003719927611542) (lf 1112510066856788028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 8707754993589701623822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730829) (lf 1008913529116033048) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228358203) (lf 9298023790048298139676) (lf 4228358203) (lf 4228358203)) (node (lf 1144037465621479638) (lf 630578719186059272) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68726792364093) (lf 792721500716531744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12148088995) (lf 1135014320561684532) (lf 12148088995) (lf 12148088995)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 8781541966586139164680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358969537) (lf 990888681219424304) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 155653) (lf 141304224751841) (lf 120958090969136) (lf 155653)) (node (lf 12148121769) (lf 131954483085370) (lf 12148121769) (lf 12148121769)) (node (lf 12819226783) (lf 8412670162993851039802) (lf 12819226783) (lf 12819226783)) (node (lf 7047274597) (lf 1044909887320621064) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828892453707908) (lf 3408183) (lf 1071984262045827140) (lf 918828892453707908)) (node (lf 7315365933) (lf 117658213859356) (lf 7315365933) (lf 7315365933)) (node (lf 745551) (lf 12013633548) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 8117459182130410602508) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520954929301) (lf 3162479) (lf 140753058660456) (lf 88520954929301)) (node (lf 434227) (lf 16107864148) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 16576544836) (lf 6376087635) (lf 6376087635)) (node (lf 8121131061) (lf 999877188910710798) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 1135014318682636312) (lf 52229017165839) (lf 52229017165839)) (node (lf 16845889723) (lf 9298113862040845713436) (lf 16845889723) (lf 16845889723)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 846764695439769632) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1044938474622844988) (lf 1597587)) (node (lf 2751782947) (lf 1035944475614822484) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228420168508112928) (lf 1135039062526099552) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 132506789388457) (lf 8781695088973470040072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1237139) (lf 3195205) (lf 140750776959046) (lf 1237139)) (node (lf 1062952877965025420) (lf 102265856147496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 12013649934) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 129751768203276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12550643859) (lf 3449251) (lf 12550643859) (lf 12550643859)) (node (lf 16443187381) (lf 16644964472) (lf 16443187381) (lf 16443187381)) (node (lf 68725987057749) (lf 13288529990) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298276040562678857908) (lf 6493974571253223391252) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095695) (lf 1008913529518686238) (lf 12819095695) (lf 12819095695)) (node (lf 35738221912093) (lf 9372062967922403770396) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668572) (lf 666607516205088776) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 8117459193125526880288) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3227925) (lf 130854501072956) (lf 1105927)) (node (lf 57727649128457) (lf 1144037463741677664) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197630113) (lf 846775145363636232) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040960235) (lf 8559955859918876213260) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 3359063) (lf 14764703824) (lf 117108257235091)) (node (lf 131403384938639) (lf 136350985551916) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 98417028661280) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 87970459942926) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51129505521677) (lf 3211649) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 1080950782456741916) (lf 1564823) (lf 1564823)) (node (lf 139103053652125) (lf 120954265763920) (lf 139103053652125) (lf 139103053652125)) (node (lf 141303956185273) (lf 9932668948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625612834976808796184) (lf 131954482937896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 7084360466799689891884) (lf 103916399599773) (lf 103916399599773)) (node (lf 107598678076773038304280644) (lf 8781370829800298774536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204578824383) (lf 130852622024736) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740061028098481635332) (lf 3522857) (lf 130849266335812) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 85772107743256) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687948871) (lf 1071931485487259656) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639781) (lf 846753700323491852) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 3375461) (lf 1071984262045827152) (lf 5838725143)) (node (lf 1369129474381430824) (lf 16107601972) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 135801497845808) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 9530015758) (lf 2007267) (lf 2007267))) (node (node (lf 14832345229) (lf 15302418532) (lf 14832345229) (lf 14832345229)) (node (lf 12416622761) (lf 8412499009715336232988) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 999920075568562268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 1062930883168305172) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008894837821505688) (lf 131954482987054) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 1144046258291195948) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 990866690986770440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889394241) (lf 999895880608284720) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286727) (lf 141304224555201) (lf 130853695766576) (lf 286727)) (node (lf 15369412777) (lf 954870336271843392) (lf 15369412777) (lf 15369412777)) (node (lf 70922862583857) (lf 1144046259230720058) (lf 70922862583857) (lf 70922862583857)) (node (lf 7047274537) (lf 120955406614536) (lf 7047274537) (lf 7047274537))) (node (node (lf 1216014783430647814) (lf 3359035) (lf 13288210502) (lf 1216014783430647814)) (node (lf 59926672416781) (lf 136349911810076) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 999897532962947084) (lf 1679555) (lf 1679555)) (node (lf 69826438324271) (lf 8781541968785162420236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715631349909) (lf 3309935) (lf 8560289170271767347292) (lf 101715631349909)) (node (lf 1482931) (lf 139652339056726) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 135804450734148) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 1152999578523009038) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613777367054) (lf 878307490923020316) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026797) (lf 1080987066340999196) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 5903597689503081414664) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 8191201133424225517600) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3178765) (lf 108864268189756) (lf 872488965)) (node (lf 11342766243) (lf 1144030866671910996) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 1117024664285020260) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052579048063144) (lf 7305550241306580729868) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 29139004497941) (lf 3342661) (lf 8781641079862801956934) (lf 29139004497941)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1071955127135223822) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 8560280119092047478796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14698143891) (lf 3187075) (lf 14698143891) (lf 14698143891)) (node (lf 9002857885867424759956) (lf 139654620758136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861204) (lf 1112516664597741638) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974935) (lf 720657309608706068) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 1135014319085289502) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 1144046257351671838) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589652128) (lf 8559955857719852957704) (lf 140752589652128) (lf 140752589652128)) (node (lf 2089087) (lf 9445624766435030515744) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 13288128580) (lf 4764852231)) (node (lf 11879653543) (lf 1135032463510175844) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933595480224) (lf 891811141637423112) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846282987) (lf 720652910756888588) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3195229) (lf 15972810832) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 102266258800686) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 46734814781461) (lf 12013797408) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014896) (lf 7305703364793423233038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51131384569877) (lf 13087522846) (lf 51131384569877) (lf 51131384569877)) (node (lf 2023575) (lf 8486258964412544385052) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 127555362160720) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 1062930883168206868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756967207516209176) (lf 878297596391964716) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9297996777246626889772) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777348) (lf 96766150443016) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881521099733975230) (lf 9445723845626832846880) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 756688309476966532) (lf 3326251) (lf 15570108484) (lf 756688309476966532)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126457193447558) (lf 806225706555179020) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823949) (lf 8560136003903971360780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429659287) (lf 3539301) (lf 1153052355081388112) (lf 14429659287)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 999897535378866224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 1062927584633323534) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 16644595832) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1062977067421630568) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 127553281785876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880453062808) (lf 878304193998700596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523358271) (lf 1144046258425413678) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777095) (lf 1152996279988027400) (lf 131407277777095) (lf 131407277777095)) (node (lf 14167680482238152835136) (lf 891809488611885104) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1106053) (lf 141303419248833) (lf 8781641067768174051376) (lf 1106053)) (node (lf 15369412741) (lf 1035935129564659776) (lf 15369412741) (lf 15369412741)) (node (lf 70922862567457) (lf 9371954901322555981888) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121032745) (lf 130851011411976) (lf 8121032745) (lf 8121032745))) (node (node (lf 11678113926) (lf 3309885) (lf 1062958370958999622) (lf 11678113926)) (node (lf 15906250925) (lf 102265185058846) (lf 15906250925) (lf 15906250925)) (node (lf 1925315) (lf 1153019920293822476) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 999876089399083020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 720660063086346376) (lf 3391859) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 135805256138820) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 129751902421006) (lf 16712114389) (lf 16712114389))) (node (node (lf 14966595743) (lf 1026927927893983260) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504349) (lf 1080989265364287516) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 639585919246123016) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653501) (lf 990879885126303776) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 8707755018878469062716) (lf 4630618117)) (node (lf 11745419427) (lf 1117010368419266646) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 1144052859924365436) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621449384) (lf 8781289767206029213708) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 83417800140907063963435012) (lf 3293515) (lf 8781650087062056714310) (lf 83417800140907063963435012)) (node (lf 3154436111) (lf 98967589650476) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 135799618699284) (lf 7449731087) (lf 7449731087)) (node (lf 1144046262788341934) (lf 666610814739972110) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 119859250970780) (lf 3416479) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564857) (lf 8264843990133075312664) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 1153030368271532102) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023639) (lf 792714903646765076) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 878300894658461736) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 1080989266169593896) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772475619) (lf 720650711733633032) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 1044923081460154400) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355786375) (lf 3178785) (lf 1062958370958917700) (lf 13355786375)) (node (lf 128104984289447) (lf 1135033563021803622) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 135798813491208) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 8117288045344570212364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 1062970465587003472) (lf 7822122132367603810436)) (node (lf 1450033) (lf 125356003328046) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 1062947929088426016) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586608) (lf 8191147080333092323342) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10805813397) (lf 11677491246) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701915) (lf 130853897093200) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615707) (lf 108861583835156) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910169) (lf 131954482970668) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 9298023798844391161900) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081112293) (lf 7305757404690416893960) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841401) (lf 9445777888822361391136) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 147336437276676) (lf 3326257) (lf 999920069864292420) (lf 147336437276676)) (node (lf 1342130966965370924) (lf 86871887822876) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 4765294601) (lf 846775145632071692) (lf 4765294601) (lf 4765294601)) (node (lf 132507057627309) (lf 990868890010025996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429708439) (lf 3457383) (lf 130856648556636) (lf 14429708439)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 891816092325429308) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 108861181181966) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 878300893584719896) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622809) (lf 8486367050803601473564) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 5903588682303826657288) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 8707854076080038838292) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368227) (lf 1026927929504596020) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8265006135112823734324) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002305) (lf 8560181059691454447664) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204359) (lf 9482770506746634698944) (lf 8781650074967428808752) (lf 1204359)) (node (lf 1026919682362589316) (lf 1144021520621748288) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 96718788228421268288241712) (lf 1135039060378615872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803303) (lf 8560289124092278980616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 3440961) (lf 122059079008326) (lf 5570207763)) (node (lf 12684992653) (lf 136350046027806) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 891811142040076302) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 1152998479011381260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828750302635262088) (lf 3252619) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363716797751741530132) (lf 138553766936676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 108863664291910) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 8707854072781503954958) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 1135014318951071772) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860061) (lf 1117024659453181980) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 8707502788712033533960) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 1071944679626932256) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122437) (lf 3260687) (lf 120958896275516) (lf 1122437)) (node (lf 15503515783) (lf 1035951072684589152) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 806225706286743560) (lf 141300197728417) (lf 141300197728417)) (node (lf 893035) (lf 7305577262904345001996) (lf 893035) (lf 893035))) (node (node (lf 83418980840616371454885892) (lf 3293521) (lf 9445777909713082318918) (lf 83418980840616371454885892)) (node (lf 131403519221927) (lf 117659287601196) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 999897533499818004) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 6493974567954688507918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143888187405) (lf 3383707) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 8265006119719660945432) (lf 1564851) (lf 1564851)) (node (lf 139103322218701) (lf 974928) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872528070710259515448) (lf 8117414150532183326740) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293663) (lf 963877533915988008) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 1117024660258488360) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 8117288043145546956808) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 120957017227296) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355901063) (lf 3375401) (lf 120952453726276) (lf 13355901063)) (node (lf 15637815465) (lf 139654084452478) (lf 15637815465) (lf 15637815465)) (node (lf 6778691653) (lf 999897532694511624) (lf 6778691653) (lf 6778691653)) (node (lf 1639378441399468076) (lf 96766418878476) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 1062971565098647632) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 139649654702126) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 98418102403120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811091) (lf 103363622961166) (lf 811091) (lf 811091))) (node (node (lf 10537312397) (lf 13087801408) (lf 10537312397) (lf 10537312397)) (node (lf 8120705081) (lf 8264916049926136627228) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 16577790056) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114833147) (lf 9445624759837960749076) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863938201) (lf 878307492130979886) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 1080987067414741036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611234) (lf 8781496930589865377800) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 891809487940780080) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 94568470126724) (lf 3473717) (lf 1153042459476590660) (lf 94568470126724)) (node (lf 4094042157) (lf 98966515908636) (lf 4094042157) (lf 4094042157)) (node (lf 7047094341) (lf 891811141905858572) (lf 7047094341) (lf 7047094341)) (node (lf 139104127393965) (lf 1071933684510654476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18143619768341) (lf 3244397) (lf 130856782774366) (lf 18143619768341)) (node (lf 1080969475564880044) (lf 136352327729216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553853078) (lf 999902483382517820) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 8781541969884674048014) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615890572) (lf 1026927927625547800) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11585104751533025091634) (lf 9371810766343270563868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008928926708973726) (lf 7305541231908302716936) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672658419772) (lf 96767761055776) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369314467) (lf 1144021519816441908) (lf 15369314467) (lf 15369314467)) (node (lf 17114341567) (lf 1144046258828066868) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 9445624753240890982408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904033) (lf 999895880608383024) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 286725) (lf 141304224751809) (lf 122057602613296) (lf 286725)) (node (lf 11611218053) (lf 1116999922454822970) (lf 11611218053) (lf 11611218053)) (node (lf 17114325167) (lf 8486457139288823463994) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 1062924286098538504) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3424567) (lf 1153049056546455620) (lf 1171471)) (node (lf 7315234829) (lf 123155772080156) (lf 7315234829) (lf 7315234829)) (node (lf 876623) (lf 16577036300) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 8191246158425383026700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84122774184073) (lf 3211631) (lf 130857722298476) (lf 84122774184073)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 1466436) (lf 8255168603) (lf 8255168603)) (node (lf 8389566565) (lf 1044913185855504398) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 1144021517937393688) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261234) (lf 8265105201110486532124) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 8559919828922833928200) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180253) (lf 7305757417884556427296) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1062952873400762428) (lf 1597603)) (node (lf 3154452519) (lf 131955624009812) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 1144046261780856928) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899561) (lf 9445777875628221857800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 3227973) (lf 8191345269503022563398) (lf 14161207443)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 990890333842407438) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 130851279847436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14698127507) (lf 3473785) (lf 14698127507) (lf 14698127507)) (node (lf 12685058197) (lf 16913399932) (lf 12685058197) (lf 12685058197)) (node (lf 53332555767837) (lf 16577511494) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 6936696429023057936404) (lf 991351) (lf 991351))) (node (node (lf 14966579343) (lf 1026927928028200990) (lf 14966579343) (lf 14966579343)) (node (lf 68723839311917) (lf 7822176178857304195102) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095008) (lf 7305577260705321746440) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513899808129212) (lf 8191246169420499304480) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 140750105870396) (lf 1006706695)) (node (lf 10920940896786848227366) (lf 1035953271707844708) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7121298999747529801888) (lf 1112492471180820488) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726115) (lf 9445399575458545303564) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339626131) (lf 3490135) (lf 14898937936) (lf 99516339626131)) (node (lf 131404458745999) (lf 138550008840236) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 135800424005664) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 8117288046444081840142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51131384602653) (lf 3309953) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 9371657643955939688476) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 135804450734160) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 990873288056537108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625756950164884652056) (lf 1116999921246863400) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8264952087519248678956) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418583777378) (lf 792708305771692040) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140203773386943) (lf 8191345248612301635616) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 756688309476966532) (lf 3162411) (lf 140746078945348) (lf 756688309476966532)) (node (lf 128105521225897) (lf 86871619387416) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 1071955126732570632) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900350637) (lf 7305757406889440149516) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268893331) (lf 3391845) (lf 1153049056546455632) (lf 10268893331)) (node (lf 1369129474381414440) (lf 138550545711156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 47834326425623) (lf 12013928496) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 990869989521653774) (lf 2007251) (lf 2007251))) (node (node (lf 14832607389) (lf 15436636262) (lf 14832607389) (lf 14832607389)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 1044956071842349148) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 1071938082557263892) (lf 17114816731) (lf 17114816731))) (node (node (lf 8265006124671624773784) (lf 1116999921649516590) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 1080969475362652206) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118569510) (lf 999873890375729160) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70926620958785) (lf 1044931877553078320) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548871) (lf 141303956250849) (lf 140749300564016) (lf 548871)) (node (lf 15369314437) (lf 963877535526600768) (lf 15369314437) (lf 15369314437)) (node (lf 35738222010401) (lf 9298122889031309770816) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032805) (lf 122054918258696) (lf 8121032805) (lf 8121032805))) (node (node (lf 1216014783430770703) (lf 3522875) (lf 990900775847329862) (lf 1216014783430770703)) (node (lf 59927477723149) (lf 138548935098396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 1044933529236733964) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 9445624755439914237964) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715094446217) (lf 3342703) (lf 8707863122861712195676) (lf 101715094446217)) (node (lf 1532083) (lf 125359358771296) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 122057803939908) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 120955809267726) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805829783) (lf 954870333855924252) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 6936615357632695353352) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8560136014899087638560) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 8117459208518689669180) (lf 1409359877)) (node (lf 11745435815) (lf 1008923977362178134) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 1117024664419237990) (lf 141300197744817) (lf 141300197744817)) (node (lf 1080992019110461608) (lf 639588118269378572) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190542357) (lf 3162443) (lf 9445723866517553774662) (lf 46731190542357)) (node (lf 61026184060967) (lf 138549740404776) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 1153019920428040206) (lf 5302181903) (lf 5302181903)) (node (lf 1144046262788374758) (lf 8707854071681992327180) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14698373279) (lf 3219847) (lf 14698373279) (lf 14698373279)) (node (lf 516153) (lf 139654889193596) (lf 516153) (lf 516153)) (node (lf 12839366271999406669852) (lf 1062958375723958342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2040055) (lf 8117288049742616723476) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843072142) (lf 1144021518340046878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 7822257249148155150376) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 8707529810309797806088) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 10738073632) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 990900775847247940) (lf 9597689991)) (node (lf 11342766217) (lf 1144039662764933220) (lf 11342766217) (lf 11342766217)) (node (lf 9445602264933327044768) (lf 891787500996575240) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1126030764565946594) (lf 7305631306099873546252) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136316053) (lf 3277149) (lf 17180917840) (lf 117110136316053)) (node (lf 1071961176731410574) (lf 105564793733166) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995510293) (lf 16577200160) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587504) (lf 792711605111881742) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51131384569869) (lf 13087604776) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 1080956280014962716) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 135805256138832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 1071938082557165588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357631641) (lf 878307491996762156) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 8265006130714777223212) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132963) (lf 8117360100739585015816) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 8560289137286418513952) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92369178402950) (lf 3178801) (lf 15838576708) (lf 92369178402950)) (node (lf 3959808045) (lf 125354526933016) (lf 3959808045) (lf 3959808045)) (node (lf 1035945575395639430) (lf 806232303625043980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 891789696731480076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3359079) (lf 122060555403356) (lf 10671546515)) (node (lf 106114751766697) (lf 125356808634426) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 1044933531652653104) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 1071934784022282254) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 16913031292) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1153049059969204328) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 130851816718356) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 878307492533633076) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 891787498379329544) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002361) (lf 108863462883376) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 9445723854422925869104) (lf 1204357)) (node (lf 810742502202294404) (lf 131954483134528) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 70922862534705) (lf 9150611986836148224064) (lf 70922862534705) (lf 70922862534705)) (node (lf 132506789404901) (lf 140746616209416) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11678236815) (lf 3350935) (lf 1071965570347958342) (lf 11678236815)) (node (lf 103915728511117) (lf 117658348077086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 806225706689396750) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 1044912086343876620) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 828750302635278484) (lf 3473779) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608782356) (lf 139653010145376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1827035) (lf 129754385449028) (lf 1827035) (lf 1827035)) (node (lf 16712114357) (lf 130851414065166) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 131951864864796) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 9150611967044938924060) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 78074452492296) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224522429) (lf 999887084515262496) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 8781541995173441486908) (lf 4630683653)) (node (lf 15503515811) (lf 1135024766928781398) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 1466487) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 9445732873716808532038) (lf 83418980732527781374738436)) (node (lf 4228243471) (lf 102266124582956) (lf 4228243471) (lf 4228243471)) (node (lf 6510223439) (lf 891811142442729492) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983726) (lf 7305577264003856629774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 119859250954386) (lf 3441021) (lf 119859250954386) (lf 119859250954386)) (node (lf 1515687) (lf 1080949682676662296) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 1153030364848906310) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 878304193193394216) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 9150611973642008690728) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 7305631303900850290696) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 1062937480238071840) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 1071965570347876420) (lf 10134610055)) (node (lf 128104447402121) (lf 1144040762276560998) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 12013600776) (lf 1630403) (lf 1630403)) (node (lf 1639370194860933164) (lf 792710504794947596) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957885309074) (lf 3211615) (lf 1071977664975962192) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 16107552814) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 1112518861070893088) (lf 134705007206549) (lf 134705007206549)) (node (lf 958563) (lf 8781442890692871716878) (lf 958563) (lf 958563))) (node (node (lf 10805813389) (lf 13087653934) (lf 10805813389) (lf 10805813389)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 135805658841168) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 8560181044298291658772) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 1116999921515298860) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 9371810775139363586092) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906709733) (lf 103363220307976) (lf 15906709733) (lf 15906709733)) (node (lf 70927023841377) (lf 846773491532791856) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 147337511018500) (lf 3375413) (lf 1044956066809086020) (lf 147337511018500)) (node (lf 1342130966965354530) (lf 92369446043676) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7047094343) (lf 1112492471449255948) (lf 7047094343) (lf 7047094343)) (node (lf 139104127590605) (lf 999876089398984716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642887) (lf 3539303) (lf 140752253354076) (lf 14429642887)) (node (lf 864788446912544936) (lf 139650460008506) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 1112497972228702268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 8117459183229922230286) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 878307490654584856) (lf 121506572181645) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 1080969474154692636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 6493884492663606050824) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 9445723839029763080212) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1859747) (lf 131954483036212) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 1080969475765305396) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 8560181037701221892104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969585) (lf 8781541988576371720240) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335431) (lf 9482770504547611443392) (lf 891816085010546748) (lf 1335431)) (node (lf 1026919682631024772) (lf 963886881576763476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 96718788228421268288241696) (lf 1144046259633373248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 8707863076682223829000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3522881) (lf 127556637229126) (lf 10134659219)) (node (lf 15906349229) (lf 138549069316126) (lf 15906349229) (lf 15906349229)) (node (lf 15906480269) (lf 1112497969141694478) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090799) (lf 120955675049996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671595667) (lf 3375481) (lf 10671595667) (lf 10671595667)) (node (lf 12685090997) (lf 139653278580836) (lf 12685090997) (lf 12685090997)) (node (lf 68725987057755) (lf 135802974240838) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 8781641049076476379150) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 878294296917508126) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977645) (lf 1135039057962696732) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 8781289765007005958152) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 1153009474127560736) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3293455) (lf 122058407919676) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 131956429316192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 720650710592782344) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255299691) (lf 666609716033650700) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371656237060) (lf 3342673) (lf 8781713137456840015942) (lf 83418980840616371656237060)) (node (lf 105015240155279) (lf 123156845821996) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 1071955127537877012) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363561) (lf 720654010268516366) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 33537319477269) (lf 3408255) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466535) (lf 9371954879332323426328) (lf 1466535) (lf 1466535)) (node (lf 123709890863261) (lf 2023504) (lf 123709890863261) (lf 123709890863261)) (node (lf 13872496543863466164280) (lf 8560136008302017871892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 35736342732825) (lf 1008913530189774888) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 7822203208151649861676) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520133) (lf 8191075019440519381000) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887615) (lf 122056528871456) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3408169) (lf 122052099571780) (lf 13356032135)) (node (lf 12416524425) (lf 1135043458626453624) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565910645915652) (lf 1044933528968298504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057873125) (lf 8117360102938608271372) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1237015) (lf 3440993) (lf 1071978764487606352) (lf 1237015)) (node (lf 11215908654132681343016) (lf 102266661453876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497172) (lf 135801497747504) (lf 134154714497172) (lf 134154714497172)) (node (lf 111830139851395718072385586) (lf 8117414147233648443406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684861589) (lf 14228676692) (lf 12684861589) (lf 12684861589)) (node (lf 8120639529) (lf 1080958479038251036) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 9932767252) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454621) (lf 954870335063883822) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 891787497708224520) (lf 1892455) (lf 1892455)) (node (lf 70927023611969) (lf 96762392510512) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 112160656171140) (lf 3506485) (lf 1044957166320730180) (lf 112160656171140)) (node (lf 3288702989) (lf 102265050841116) (lf 3288702989) (lf 3288702989)) (node (lf 5436383241) (lf 1112497969007476748) (lf 5436383241) (lf 5436383241)) (node (lf 9298240007368016167116) (lf 1152998479011282956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18143619751945) (lf 3260781) (lf 140752387571806) (lf 18143619751945)) (node (lf 1080969475564880040) (lf 138551351017536) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9076798001593970114710) (lf 108863664209988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 9445624756539425865742) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 131954482806808) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 8265096193911231774748) (lf 12819341499) (lf 12819341499)) (node (lf 1144037465621479582) (lf 630578719991365640) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658288700) (lf 8117360113933724549152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12148121763) (lf 954870335869190202) (lf 12148121763) (lf 12148121763)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 9127460872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358904001) (lf 1044931877553176624) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 548869) (lf 141304224686305) (lf 127555160834096) (lf 548869)) (node (lf 15369347241) (lf 1135014320964337722) (lf 15369347241) (lf 15369347241)) (node (lf 17114325151) (lf 9150539925943575281722) (lf 17114325151) (lf 17114325151)) (node (lf 8121032807) (lf 1071931485487497224) (lf 8121032807) (lf 8121032807))) (node (node (lf 1215997190170861574) (lf 3473719) (lf 1071986461069115460) (lf 1215997190170861574)) (node (lf 33538393350157) (lf 125354795368476) (lf 33538393350157) (lf 33538393350157)) (node (lf 876635) (lf 990890333708189708) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 8560181039900245147660) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929289) (lf 3260783) (lf 140753327095916) (lf 88520954929289)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (node (lf 12765696389844770185298) (lf 2023492) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8389566549) (lf 1062927584633421838) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844549654) (lf 774704902311346204) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1548349) (lf 9371909845535072895004) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 8781280757807751200776) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180221) (lf 103364830920736) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 1071960072789721148) (lf 873787397950718084)) (node (lf 6912548903) (lf 1117009268907638868) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 1080990369707769956) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803241) (lf 8781713103371979554824) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1728659) (lf 3260741) (lf 8560280150977884684358) (lf 1728659)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (node (lf 5436465167) (lf 999897533097164814) (lf 5436465167) (lf 5436465167)) (node (lf 131407411994799) (lf 140746884644876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14698373277) (lf 3506553) (lf 14698373277) (lf 14698373277)) (node (lf 16443220149) (lf 17047617662) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057693) (lf 990900781685899334) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 720657308803399700) (lf 1040503) (lf 1040503))) (node (node (lf 14966841503) (lf 131954482855966) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311901) (lf 7084324430306089467934) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 666607517010395144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 8707755003485306273824) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 8560280145480326545468) (lf 1543626759)) (node (lf 10920940896786378440712) (lf 131956697751652) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9445602264933595545776) (lf 98415418048520) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846266603) (lf 6493974566855176880140) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3490139) (lf 15570108496) (lf 99516339658901)) (node (lf 855780697969049742) (lf 139649520484396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 891811143248035872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347121) (lf 8191075022739054264334) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537050976269) (lf 13087473688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1368215) (lf 6346436651858344083484) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 122057803939920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 999880487445495828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516225564) (lf 1135014319756378152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 9297969755648862617644) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134568226422340206660) (lf 7305703361494888349704) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881521099734106334) (lf 8707854082677108604960) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 83572078723204) (lf 3195179) (lf 14764703812) (lf 83572078723204)) (node (lf 128104984289417) (lf 94568200896536) (lf 128104984289417) (lf 128104984289417)) (node (lf 126458200121538) (lf 1071931486091722760) (lf 126458200121538) (lf 126458200121538)) (node (lf 139104127639725) (lf 103363488743436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671562903) (lf 3424613) (lf 1071986461069115472) (lf 10671562903)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248672278) (lf 16577331248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 999877188910612494) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 1966147) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 1153042462899437660) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816699) (lf 1153002877057892372) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079196) (lf 1135014320159031342) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 1080980470479093806) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777123) (lf 1062924286098440200) (lf 131407277777123) (lf 131407277777123)) (node (lf 14167680482238421467200) (lf 1062946276330995760) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 286739) (lf 141303956250817) (lf 8191345257408394657840) (lf 286739)) (node (lf 12148121733) (lf 1008913531800387648) (lf 12148121733) (lf 12148121733)) (node (lf 35738221944865) (lf 1080987068756918336) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500738601) (lf 127552476479496) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 999907975236288582) (lf 9961593105864873598982)) (node (lf 12685025453) (lf 139648446742556) (lf 12685025453) (lf 12685025453)) (node (lf 1925325) (lf 1062947927746248716) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 9395896332) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715631349897) (lf 3482023) (lf 8781650099156684619868) (lf 101715631349897)) (node (lf 1466531) (lf 16107962464) (lf 1466531) (lf 1466531)) (node (lf 1810651) (lf 135804584968260) (lf 1810651) (lf 1810651)) (node (lf 16980582645) (lf 122055320911886) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805829775) (lf 1008892084880957468) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311931) (lf 9371954881531346681884) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 639585918440816648) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719037) (lf 87966299488288) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 8191246184813662093372) (lf 4630585349)) (node (lf 11342766215) (lf 1026938375871692886) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 1135043461646352504) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117020816129425576) (lf 78074720927756) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801155093) (lf 3195211) (lf 8560289158177139441734) (lf 46732801155093)) (node (lf 61027123601455) (lf 139649252048936) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 846775146168942612) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 9445723834631716569100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 102265185861778) (lf 3375485) (lf 102265185861778) (lf 102265185861778)) (node (lf 93696104730989123072213014) (lf 7084252369413516525592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1071965574978715718) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089207) (lf 8707583860102396117012) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 878296496611885096) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 1080987067146305576) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 8781316786604770230280) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747998) (lf 990879885126402080) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 999907975236206660) (lf 10134560903)) (node (lf 15637749927) (lf 131956831969382) (lf 15637749927) (lf 15637749927)) (node (lf 9445602263833815416992) (lf 1112497968739041288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 720652911562194956) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3293533) (lf 999920069864292432) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 116559910174766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 1112510064977739808) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837104) (lf 96766553096206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10478020867438799912972) (lf 11543273516) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515577) (lf 9150341751067296202780) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 129754385449040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 1153002877057794068) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 1035935128222482476) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 1080969475228434476) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638241507) (lf 8560081958509419560968) (lf 15638241507) (lf 15638241507)) (node (lf 9408965512754617893054) (lf 8781650066171335786528) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92369178402948) (lf 3211569) (lf 15972810820) (lf 92369178402948)) (node (lf 1342104577880981538) (lf 126454038577176) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5436399685) (lf 1112477078286237708) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091597) (lf 76971183210508) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429642899) (lf 3408231) (lf 127558113624156) (lf 14429642899)) (node (lf 132503030833321) (lf 16107651130) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631447) (lf 1062947930162167856) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 1152999578522910734) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 17047249022) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 7896071240443822080028) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 1153051258992459884) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889607277) (lf 8191345242015231868948) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 319523) (lf 954870335466537012) (lf 319523) (lf 319523)) (node (lf 8523341883) (lf 8264979113515059462196) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 108860778528776) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002353) (lf 8117459201921619902512) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 8560289146082511536176) (lf 1335429)) (node (lf 1026919682631073954) (lf 1116999922857476160) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 70922862469153) (lf 9298194946625347829824) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835916005) (lf 8191345235418162102280) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95668115988614) (lf 3375425) (lf 1153030364848586822) (lf 95668115988614)) (node (lf 130304812916909) (lf 123155906297886) (lf 130304812916909) (lf 130304812916909)) (node (lf 128657491853506) (lf 806232303759261710) (lf 128657491853506) (lf 128657491853506)) (node (lf 13503584176538181550126) (lf 1062926485121794060) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 828746454143238280) (lf 3506547) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363716799950966136882) (lf 16107995236) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794259) (lf 130853897093188) (lf 1794259) (lf 1794259)) (node (lf 16980549861) (lf 140747018862606) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 131954482839580) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 1080990364875931676) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010214945) (lf 8117206978352254140424) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527069) (lf 1044923081460056096) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 9445624781828193304636) (lf 9463472261)) (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 806221308240166920) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449976939) (lf 6936642381429482881036) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237074) (lf 3178833) (lf 8707908146763358076998) (lf 83418980840616371656237074)) (node (lf 7449468943) (lf 105564659515436) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 98416223453204) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107241) (lf 666610815545278478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119859250970770) (lf 3539325) (lf 119859250970770) (lf 119859250970770)) (node (lf 1515671) (lf 7822194189957278826520) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 655411) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515496) (lf 846758098370002964) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 35736342749209) (lf 878307491728326696) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 1080990365681238056) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772442787) (lf 720650712538939400) (lf 15772442787) (lf 15772442787)) (node (lf 141304358985967) (lf 1071944679627030560) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 1153030364848504900) (lf 11208351879)) (node (lf 12416589993) (lf 136355549569144) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 16577003528) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517228) (lf 7305703363693911605260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7822230218758660702340) (lf 3277151) (lf 1153042459476590672) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 136351119769646) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 1153019921635999776) (lf 134155184283858) (lf 134155184283858)) (node (lf 958547) (lf 846754799835119630) (lf 958547) (lf 958547))) (node (node (lf 12684894365) (lf 13087703092) (lf 12684894365) (lf 12684894365)) (node (lf 4362543145) (lf 7084324429206577840156) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 16577708126) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 8707754996888236507156) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454623) (lf 1135014320024813612) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8265096202707324796972) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443580645) (lf 8117414143935113560072) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841345) (lf 103365904662576) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 147337511141389) (lf 3391797) (lf 1062970465587003460) (lf 147337511141389)) (node (lf 1342130966965370914) (lf 94568469331996) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436399625) (lf 98415686483980) (lf 5436399625) (lf 5436399625)) (node (lf 139104127590573) (lf 1044912086343778316) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 127558247841886) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 123158187999296) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951382) (lf 12617932860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 8191246159524894654478) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 121508719730837) (lf 121508719730837)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 6936606350433440595976) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366109) (lf 792721499911225376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11611218083) (lf 1116999922052169780) (lf 11611218083) (lf 11611218083)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 8707754990291166740488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969569) (lf 11811815472) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1597575) (lf 9482761497348356702400) (lf 12617023548) (lf 1597575)) (node (lf 1026919682631073924) (lf 1008922877850550356) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 96718788228421268288176160) (lf 9298167936022699835476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835915945) (lf 8781650052977196253192) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220755) (lf 3547567) (lf 129755660517446) (lf 1220755)) (node (lf 15906218125) (lf 139648580960286) (lf 15906218125) (lf 15906218125)) (node (lf 129757137707148) (lf 98415820800014) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735783) (lf 122055186694156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550660253) (lf 3408249) (lf 12550660253) (lf 12550660253)) (node (lf 103916265447573) (lf 16108011622) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605909) (lf 13288128563) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547829) (lf 8560289127390813863950) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546511) (lf 878307491057238046) (lf 10671546511) (lf 10671546511)) (node (lf 35738221977629) (lf 1144046257217454108) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490593) (lf 5903624711100845686792) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131228) (lf 891800692518862880) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3326223) (lf 127555966140476) (lf 1155205)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 806232303356608520) (lf 141300197695665) (lf 141300197695665)) (node (lf 909419) (lf 8117234002149041668108) (lf 909419) (lf 909419))) (node (node (lf 86321931657363) (lf 3391829) (lf 9445795924111591833670) (lf 86321931657363)) (node (lf 131404458762415) (lf 125355869110316) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 1112485875721568288) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 7305631307199385174030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 51129505521685) (lf 3441023) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466519) (lf 7895918118056491204636) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 120952453726259) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 891794094777991188) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53330676293661) (lf 1026927928699289640) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665325) (lf 1080959579623637036) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971973) (lf 8560009900915381501960) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 127554087092256) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1122313) (lf 3424553) (lf 127550328799300) (lf 1122313)) (node (lf 15637881001) (lf 1144050657881211000) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1112516660436992008) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 8191147079233580695564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080579607) (lf 3490145) (lf 1153043558988234832) (lf 2080579607)) (node (lf 1369121227842879528) (lf 105565196386356) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269653364884) (lf 891811144321777712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 891790796243107854) (lf 2023669) (lf 2023669))) (node (node (lf 14832345237) (lf 14362894422) (lf 14832345237) (lf 14832345237)) (node (lf 8120639513) (lf 9150359765465805717532) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 15973376110) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 990873288056635412) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454617) (lf 1008913530592428078) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 9298167914032467279916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029942616135) (lf 74772159954952) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590881) (lf 11811717168) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 112161729912964) (lf 3522869) (lf 1071978764487606340) (lf 112161729912964)) (node (lf 7315267629) (lf 105563585773596) (lf 7315267629) (lf 7315267629)) (node (lf 7046995977) (lf 98415686582284) (lf 7046995977) (lf 7046995977)) (node (lf 9298240007368016167084) (lf 891789697402585100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 31338296188949) (lf 3309933) (lf 129757942218856) (lf 31338296188949)) (node (lf 1080969475564863656) (lf 139650862661696) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1794139) (lf 135802974158916) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 9530114062) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022421519) (lf 1116999920173121560) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 8412670146501176623132) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144037465621446814) (lf 76974940848136) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768237) (lf 8191147090228696973344) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15369347235) (lf 1008913531397734458) (lf 15369347235) (lf 15369347235)) (node (lf 12819325087) (lf 1080969476167958586) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (node (lf 141304358772929) (lf 1062946276331094064) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p37531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6c77952a18b3a4a82951c4a71de54a8624d816f0a1215f42a3854b0f824a7e38c87a0a53b0514297529b890a427c32b88f9125a21bc04a82a505c210448155299a13205147d05297813e467293ec02b24f94a561da831305460852940d281252701340484f57828201da467d033094642c4467813902963d5c948c09f251f145409848cf894e3be4241852f119e2364438928d85c20a9404a528b8a7e2bf2944d0370f7640d2942c48521624a148175287893605bc03e52858512195a941c69b0d9d4a0641688f9090a195c6fb8e8924ff00ac03a527d890a498293dc7330e5e160293cc48d24ef1ccc3978578a4eb097403547418e821be2939c313043549c67d3925d1c9949be2c990f2a4db164c7c8526b8f7615f23c1c7830f1e1be2934c05308d5499e16386b4a4cb00ec0325263891e1af42f586aca4c3494c03a525f851e0bd292ec779051a053492dc657225601da92cc42f08820d3292bc48b24ab0c441878026a4a744ac32b5251a472025a927d0ed0b263ef2926c10f00cd492e251909aa2e300ac1219170a49317ac235524791b221c2922c7bb1029490e23790a2a48309a491fc10d00d548f6018813b00e548ee034806706de045291cc19503320d3291bc2270bc148d6018807922561952919c8d911fd48c624a857a8d371a6c24b522f81de13da8dec72f080246f23e5c72f0f9548b61e287610f410efe18683bf065601040fe809f004d48ae1b8826aa4530c2c06383650655489e2ce854a916b22d42445225864a0f6a911c835112a22f28f1c3fb088d1d2639687489053246c414474d8e5a1d3249cd1e31271488632b921f9072487649688f8a2971cb48a5521b86e6452a90cc6272429485e1fd87fd08990dee182837a927724ec49c52158e5a0dc43a3521383ba112a451c92d11454846079920f897613e2455c835112a22aa906c8d3125622da44ec89d113e24da43cc92310f1222e49d888aa417100c16352098c3a4812903cffd1fe611bc7f25205846217e28fec3f723f9480e1a18110a403173437c51ff815e3d228ddc72d06e246ea8fec22d05ce0b1a8fdc72d0c4a1d1a8fcc72d237547de38b86690f3d47363928355239947d620286a3045a0b428f9c72d06e21c3c3138746a3e3189c48851ef880a1aba8e7c717239d47b61b483fb05e6111a8f5c0cd0a8d47a6392870122521cf4461d1e3118521fe0a68f3c904b209443f431986060c628f3c72f0eb61f1a45fc933117d479618583cb06c21c6c19551e3927624728ecc35d0e4a4762430c90f10c147861b0821aa3bf19c43d2489b913624864918920a3bb1c5c3d151db8eb61e828ecc2490e7a475e430890f1249475618583610655474e33882a2a3a319b410d51cf8cd21e828e6c73d062e472e43b891ea39307148e3c82d125a21528e2c71b0f45470e38d875b0f454706412889c91e7243c47951bf8e5a1c448df83350e8d2446396871506ce1d1a413c82712221b72424c877109146fe2d785f890ef24cc43b51bd8ece1f2a440c82711020cba42fc89b1246217a476c93b11d946ee3878746a3731bc41a64897912e10628dbc72f080a1f2c3e686f1236b0aec1a651b3861a1cbc3b386f8a3633f9c3b88fe0a35f0f1c10d51ad91da24ec42d51ab850a18ec32b51a99276230a166c75b0f910b2e16583410599469e0b581eaa34b039408b51a381d6045a8d0c1f3047921164848844a33f12ec26e519d8a1e04c23d4c191031a04d418683850dd20d323d2c7a90dc21e928bcc73301d612ec27b4c318e5a1c448be4c2f8e5a30ba2dac7190f4d113e396917882371cc411a85b50bed044e08d83370225112e2278333089530be1b887130e95306660c8c2f0fae30c28cdc09f02611ffe3ff83fb0f9546661b7826aa32f059c8cac03d00f9464e08c819d0699464621f842d0699463e14f849d007e01fa452c91b114946361b4826b23170d0422344eb8e5613aa8c4c49b007a05d403e518786da1d32235c45508d5461639683710e99460e1b4836f03d11386399869b092e13042b8876509ee0d0c3e544d989b21b9427051818dc21bbc26b517f852201fa2fdc2310bf545f61b8874aa2f70dcc3a6517986e61d2a8bbc2390b5e17da8bac7110e8945ce0798577080e13dc37787caa2e301d48b7c2df22db20b4496886ea2d70244049806900ce03cc201836f224945a64958864a2cf16fc32a516586c211228b1c14d0ef201dc29791619062457e48488cca2bb012c25680889047208c434515b8c86125a410c8211149456628886f8a2af1e5c37c5155a25a09c2433c92d10cd454e158808aa2a3022c896d12d10cd453e28a8496a29b18fc1558270a2971c3c3a45149803a005c1338068904320844178074a28f007400b8068a28b18ec32a514387ee0b428a0c25900d144fe012801d0bd611aa89ec0fd038944ee432892b105544e6025808aa26f09840345135806601d2893c4070eb6449a899c48504e144c64158837925620da897c107069944b64968838a25723fc46c883291bf238446f51298972139a893c72f0ade1fc43e551258e6208c41a6512383f60834013512186d6076408a511f87d206ec210511d8e5e1aac88dc2390bf9446661686051775445e11885f6a22b03ac27b425384ca094c1a6441b86a20e2420d45e18b5a1782889c1f7040a009a39bc7250e6d) (ReplayFast.packedGroup 6 0x12942518cf51d123ca475f90ad1f4642c628a8ef09f4712148584ef183364aaa75fc7730eea42a2745d0930ef2423267ac7b510d23a0c67a84a71d16103c7ab883311b221c417082a51d123afc9254e899df21de477a4e839d121de47414e8b890a49c47d14d2f881e071a434c7b51a5e21a4745924b21261dcc84b85a10a1e1db46da4e8b8eda14242ce8db582b2152a434cd2f19ea1ed42478db5256e492c8498e7f211e41243b984b1212e3bc42d08773212e00cc68d8d1d0eda121403a883311b223fc438886922ce424435e8e8b0d621abc3de85ed217a0cdc02a9250a17b49641a68743103d3a2e24282a505c238ae1c782729b6b12346978cf50f6a38ac8498e7f0ee6425c6da8ef109663a2c84a4db5a09200cc68d859d24f2066c048809500ae0154152807524b220cc41781e711b2246c09c88711086123428d876d05c20e840ac85491b6a04c42648099017538ae2ce848d19ea0b4c25384a51c563be485e819b012a15f43518f389c571294253848d0f6a1dcc7158efb1dfa3a2e0c992aa9c571ed43b984a5091a066c94980911d16006c715813902613a2e74692ab1d1538ae25285510f6a1dcc0cd92a719ea0b4c24280771066236447f88710caa16ec71592b985c20b94152823f012e004c00e92c09c57121467a80771066236447f86550b761674246819b0f6a1dcc93c82d3071e4ae404b8013003a015c02a8e2b1f524a946999057069a459c85d825f25830a8c10c52b980ee20cc46c8869090a0a941394e2b894a11f482a4d2fa572422c84f84a7094a142471587b50eda1dcc6978c9d1df64ad677e859b1f4b3ea43dd8545242215e2697c4a71a5e129467a8fa5256a103c7ab8833105a2364496887110aa0b84152809502fa12d40e352b59d1a3a2c8f0c1a51f5138ae67a87b5090a123c71584a7096612c48498e7f1f3e412484a908f0ee63d5c207909710661eec46c88ff10e2459c17092b5212138ae2478cf50f6a0b4c2428e2b256e492c8498e7f1f3e412477887731eae103c84b883311b223fc438865522ce0b8417285bb21220a9411f86bd0d622be404987bd088a004c00e91e09c5733d46978e2b1cfe3e7c7788077081e4afe41988d910e23e9e17082a51d7f069404a4e2b9a5e33d416984a525823be47d390bd081e069495f4d2f9a5e3afc0a08e2aa5831ed43b992c115124b0c7d28ebea5870b4c2078a7f0896204c25a8a84a56b0a9495a52c18a7a33d416982a3096a2af295fcfa908964af61518ab6a5770c841a64fa5834a3e9295cd24b21154ade8599095095e423a859c4a5094642ca95ac6bd0d614ace35182a3179d4ac62848fa923b615f2957c16b0a8d4ab60118496a557167c93552a58f8a15f285fc03b021e097403750b1a162497485250ad890a3a3485f925d21594a6e3dd86b0a5131d841c2528588b21be2855c03700f940be0aa902f00f9223e496888ea14f0dac22250378b0e14ba819c10d069940be2468130a05b04240334f85854a10241704f3985462b02794c485217a3a2c92e90aa9c9b00fc03e47b58f6a422a71dc04d012536d67a89297211934d60d292969a5f069409c8d2f1c9a04f428a919b1c7534be09c8141029a051c7d192971e5133d614482871d1120d644a88348f6b1ed495148cf8f76142424d81750b36151c46785788f6b492c0d287b490af242442b4b2190de0b82465c92d1195233e26984f890cb004c00e92948f6b129c77984a5254a4a6c25184850f6a40bc81b9033206a33d494486571f5223f48168909119a233c7c2859f10c9233e251902f0906164c2978139027e4a4479c47b5894a4a9494d84a3119e4a4c3da8df31bf2313c6fd859f0f7621962be857f0a22024402a84f88f6b233c25292a5094612143da8d2f216242cc942927d11ee23e4742892b125a21944378095054a0b8416f824304e642bc1c686bd02aa2a223dac4a509464a9494d8db505a6121486090bf1a6a1e9432b88f9012a2c9449682a50da61a84351886f0bfe2c8459682e105be089c2f283eb0f6a23c64788923127d34be25292a5119e167c853809100ae015469787bb0afa15fc288929d8e6613e2697cd311a5e49640aa81e6a14f129485392998f764a0628a857c9b6b36d485392811f5242c493e8e84a50342fc93e8e8ca14f42f493e8e8a9b6b4a1c0098090919f129c25292a52536128c24284832526233c6da8df7254e195c9558df0919f492c7d0840f254a4a6c24284832502233c32b88fd12122334853929d2159429e24292a5081e233c32b92ad25321eec2be8495214d233e8548593119d429e207848311f223f4496890910de233417082e5054a090c35886bd214e4a762c9929ca533103c95284850b06233c32b88f9125a215443782e500c24a640e548cfa54a233c85452ad894a121424190bd2156195c955c593028a4aa647e915f0a5d4a067d084a5254a4a6c94090a30a1249ec24d840f090a4aa43dc87bb0f7e42f4697865711f223f4496890910de224417082e5054a08fc12180972172004c00e801f00ae015424b834d25560c4c19083b5027a3d62955c21b0b9e1932946c5090af94a067d2840f250224b4437928ca54f37cc6fc8dfb1f5314243dd92a69f4b128c25284851f563e947d492710f763e8c954c509254f166c2be52a584f609fc8194db59d7e4a4c6da529b894e)) (q (ReplayFast.packedGroup 6 0xb841d882a506ee250604b801b026d21463bc8850919f007410c48518942430a34dc01d042913e614484630f6a12b425084851f5e3b043bc865711fa242444888cd034a1ed425084ad1d82118c7d7869b09f20ec41bb85150fcf04dc3d7c01b01211a6e09c814b25223caa27cc7b5094212ac7db84111f721eec2318faf090614bc2c192808317118c3da84a9094212140c58385a19e3a4c92e90da8317118c3da84ad094212140c58e2d1e024974783418b8f6a1284231869b081e3ca40d287b5094212ac23184ad0d361f9c14488cf081e12a41698095058a0a8c4a1818b08961e945e987730ef2435a0c5c7d10f76062c5ab881316b9062e0bd8515013e49ec2c08137061a0e14377874f09f2037419b8445174e2f541f987270f5e062c4a088e110a1250e25084ab0d361f9c28a926b1d7d233e0a081451d211f9e24290d524ba3a6234dc4851f6a3ebc92e8e4e88c71a6c46785a90f6a128486487b5095a128477f87b50d36233c4e6858308c6069409e81390512103c28487b50942121493d86990ee6195c47c892d12861fa43d58581233a029c05184f88d334a5c7b3453da52e3d92231c7b50d3614f446782d3089627342078509093612ac2508b790fce15b4606898b16ea2dbc24b84630d322dca606c49b094214fc866877318362864606849708c61a6460b47e7881e1424169844b093649ec3f3898b16ea125c941869d0c96160404b805509f21b9425d87a10a991f9e20787e7219927362508fac919f1ed434d84a90942166c862453d8b0612b425082d3119e166c225853d1c5a3c1c7608f0b0282103c53f87e78ee64a2a29ec583119e166c2508d35081e14f474b828702821f9c7ab453d894212ac2c188cf0b3634d4207850905a60a240d2844b012a14f409c8141027a4a5c71e453d96f20a8c5e789cd16ae1a7429e849696f343ac367877316ea14fc60d48cf895a12a42508e9321b63c0c7d8828b0282103c93887e7906620b446c892d10e2215417081c7054a1a960be80948d371ed425684a909420b4c24288cf08963e1424d869b1e063c1c7608f0b0a120a2420787730cae23f448488910d4a04e409e854b0a8e3adc38c809f0f421aa63b081348d4b12a425084ad1e0614242558f09193e328424d83b106ee1a9234dcf8509360b4c22584a90942121434d90df21b63ec43b984110512195c47e890911221aa409c813d1f4a3d84287803d013e151c04181350e3248b2354c4a90956128486e83b10a1e0ddc6a48d4709361a960b18b79131604d42a38497014e1c64744469b9f0a0b4c22584a10d363ed420784a10956439c284849b034a15f404a86a30d52285424b469b8a123e1424282890d36103c352865711f224b44378fa68d4b126c3b68cf48d370a247c282d3089612ac25084851f723edc3b984110cae23e4496886f12860694284849b252615f46db87ab0fce1cd4284857d05ca0b8411f8243054a3ecc04b801f092e1a6c3528c1b0c561c5c9584f85895a128424291e11f0a38b47838ec11e160a2c3b992531ead478625484a1090a3a4c86f90db05161dcc92992709f0b12842848d35081e3afc794ce97050e4afa75fc1a50512103c16984ab0942121404a857d054a3afc3b9865711f224b45904ebf88964acc8754d35890a3ed47dc8e4f05121dcc32b88ff11b220cc03b8139028e34d479548cf8f6a12ac25684a90942233c86d8f0723c2439a467c7b5095612b425484a1090a0a2475f865711fa24244488f850936492c6508c9f1e063c2476085090f763ea4207857901e6233c75b813d07620ddc0b181350a96008c053878d1e51492e92584850512195c47c892d10de4b0c2078fa6a58712ac25091e11f6d3e1624282891d7e195c47f88d910661ed425684a124e23e147168f571d8149c625484a11d263d5c7d84f858f6a0a242428ebf0cae23fc46c883323c212ac2508fb71eae3a6275fcebf0eda1ed47c2924a9f4b04e4287854a9f0b126c2848cf49d7f1db43da84ab095a12a42508f851d7e32847818f090a123e9275fc7b51f0a1db425584a11d7e492e25484a121893afe75f90ca9f0b1db414484ab095a12a4250848f24e23c0c7168f091d823b843dd814100ee492c4198f0511b21af44388f84a4e31db425484a1218a12ac25082d325863a6473792710d7a11c474a52c3895612848f092c2a4e31eec93852c385123edc20792bfa57e3d5a960c0e724754ade29692b5919622e2953c8f9125a22e2938c81b102a0db422281ab058a15f424a86b09f0b206c7c286b09d7f3ea40d48ebe8f6b1ed48154841925a2102928c3430889492e242803322ce44ac03c52119f521eec2bc87332421489e40d881506da1112907c0bb215b246c42148dd924223727d5c22d0591327618683848f6b1ed4845486986e60d323dac7b510d2427c3bc909890d321a464e8fa3807e4a1a7adc509244d327664e924a9d07013401b806890b3225442c4c9d90d2126c25284a70f6a1db42848e831df2327477d877325693a0e0d28e829e533a2424b4ebf8a12166c3dd85450af23a2e399920e9d13192c32486f89d071ed43b688691d061dcc84f4e838a120b4c7418fa908963eac2078e89027204f48cd8f5a9d13126c0b1813113162dd400d84970d3a025a741c4a50a12126c860859b19eb058c2a548698f6a21a47418e8b094e) (q (ReplayFast.packedGroup 6 0x20fe44a883e915f24b4457450791c2141a462c8e11189230647088c0909b238442648e9921e23a2231c93308c5240e499893091cb24cc47248d991b22512449c8d911252226495888891a724ac48148c79256234a36ec9190db922ce48b86dc9163245436e4507918e141a244c8b1091122be4578488915b22cc2444889915a1222197c889065d221e443832e910b2214197488391060cba89cc4ad22714826396921aa40b1cc490251fb8e6248228f9c4c3245d0b3639782cca3db0dc48fd51bf8c2e46fa8c3c7fd23d91ffe39787fea2e71cbc8b9517b8e5a45ea8bac72d22e945f63969186a2ef1cb48be511b8e6245da2fdc7310bf5119e22a84668f8f1cbc3e347cf8e5e1f3a3e4c72f0f91131e22b84c68e971cb43a547478e5a1d1a3a2c72d0e891f3639787cc86570c2c19545f98e6217e288bc731223517f639885fc8beb1cc42fa51158e62445a2fbc7310bed11b622a846c88d3115423445b988b216e2618c733222913d639984f489fb1ccc27e44f78e6613da27dc73309f5242640091f2920f189461848d78d2a158c483890911ad49ee2f9823ca4e30d34085832101a13ca62868f28a4d70ae48d0525b85720d32485c8d91215494631d82852469492e3d68694a1b7042486d523f887a4382916c0410431438602790e0a3c310ac15f82fca1cf177431650e180a20d3286dcfb701a542c631b8694a05314242ce857a9f6f006c0324fb5893605bc8554fa7917220b4039406f84ce01b6036801300dd3e963bc852e843f097c1a64217843e005c10b4f8580ae0b0c0494f57833e0d32794c50b0df13c0e134834c9de3008406b4ec18c6618c42d785fc9d7f1cfc40f4eb78076098410f4c178a2a069460b482d925a20b274bc457092d36de20b90449aa340843b890289a6b283c50d87d9142d23364668909114d305e3d78130981b063c94b4bd58eca1f2a5d3c7790cad2dce1518b7296f300ac121807522da0b925b9c28915812dbe8b682e09287013448dc03900c9244e3de82c50d6121961fc8865035923fe928811091fb103c95e4851890a120c3bc885091f31dd4878489195fe2bdc3ec8afa90cb0cdc2224843800a09c23dac33505911a6620782e08a7b0054010821883171ed425090390f6a12b4250818b1dfd0e167d492a08317062c0c7818b070a024400d8013205d0e160c5818f0f6a062c29e84a909420e1434c8843219e053474948438272210c748814b252238f2421c139028e05344a14699908604e434c8e93028e4a5c7b04699912214247d488650d31224609c8e97028e4a5c7b1486584f612143b9865712022194439c89510e521c60f381e306d6111a432c13904f60b841528097003604c234cc1391d36051c34c4843a52610444218d7d1c0238240a68fa91bfd210e1d3841104f62194421887124fa05348694871a1623a6a432ce9324fa436a421cfa91d3649f4874438583164a4c3da84a10a7a09ec2548485070a35f47008e05108649746ff4843a52612147d48e090ee6496a1c2c3850f6a12840c5827b0952210c43290cf1d26436c3bc927c90cb1ed40c583851086128429e827b05a621946a78d5121a63a5c03b883311b221c444982e105ca0a9411f80970026007402b8055252a1dd48749259122521963da818b070a210c29e827b05a6121443284a10ee61de485890d69087128429e827b0952210c7498d471a92436c93e80770eda1dcc41990df11b2168443882e105ca0a94121809721b2015c02a86bd24b2206c3de90bc9087128429e8fa9108611cc830484384f60b4c242884310cb195c47c88fd125a2424437889105c20b94152823f10ca025a421c4a10ee623fa1c2c18b25261ed4250853d04f6121442183851afa37fc92e8e04870b1ed40c5853d094209ec9498843095212141c287b5031614f4250827b2526210c20884091226246c85890e89237062c3da84a124fa3a6c2cf87bb1de2144c5b787a70e1e246c40e4b6f9036246e35e84791d29244e250876d12261de4874859f0f76206c35e847921c1244e25090d70b3e1eec40d86bd08f24342421c411095212844218e011f523822421c411081212a425089131d26436c86f927d0056168403b876d105e246c42181590a1e15248ce81e50992026404f80f9016a3d82489c41109423ea447fc47320c914f625584a9094212148738e9921ba066c92e90d511fe04e40a3853c91ff121425084ab21ce0a2474c84a921ba066c9498e07005601d441988d911fe19542dd882f1236210c438927d24ba435416989132571273625d86f8922712a425584a121ba167420483a102b246740f2853d013203e4059485584ba48fa27cc7430699062e3da818b09f12146954865689f3128481c446392261b720c5c7b509521284242848308c6062c27c90cf21b63ec43bc81450512103c32b88fd1212224446683b50a620c4c2648b6f1ec2133482e44f98f6a13e425090c889f3062c23187b5095a12842428483051213e4207885102fa27347808779028a195c47c88fd125a242442a8891119a0ed4298831309922dbc75b80af03852dbe01e815b013e03624e6c1a510a30a2425584ad0942121424189cd10a23c0478487790cae23f448488cd0a5e160c2ca92991e15273609c813d028a250e9488f5e90a3103c14484850a2a214432b88f911fa24b4484886f1122) (ReplayFast.packedGroup 6 0xf4c914542f815e040244dc7e106b61cec44d841ca85b1d6c3e550378a0240daa15c509092d50a635d86aea84f1eec359517f807e45fa918d2310af2101c3e4542590c221ea9d9d3b323352176122885d0b89508e24a8680a843143c2a3541f854a44e242ec8e510b94bfe2cd92fea83b00f40ba8082a8371454a0cc15b2335505e0159415828601caa09c50f02691226244915f0a5550460a981932335503e396862aa6971a1c340875d26954d2628a9348a81b479410b540b84b60a4c17f540983360242a03c501275950163c885a10a96125433e5403a2624c72a00c44305fd4ffe41f88bca7fb1e442a253fb91c204da9fcc655225744ac03a53f7833649029fac19b0af94fce0188074a7e320dc43653ef8b36152a9f6c2a9106e45a48a993eb80164f229f4c5ef06994f9e1b28114a7cb20dc8ae53e38a2a06b29f0c5bb24e54f7e13f804522520aa49eec823107a021a9edc6430d614a460d29290a5874b0c45653d9993a1da424b533fa67e15829ebc027018a08729eac27f274d4d062559340835306a404853d38c7622229e8c63b115d4f3e0d59292a79b15842718468a7970ac404653c98c7609fc13853c785524f1631d8270a78704d49b18130a783098410d492380a611ac4918468a77f003c13851538966454a9dec49b02c601f29ddc7710b2a14ca9dcc3550e714ede15b9138a76b152c2a387190eba1be2200c76708021f229d9c3ff02694ec60d29292a75f0a6403f53ada2be12229d5c693121620f2960d2c100cd4ea631b86549e07095478153a78c76459a9d2c4af1111496e048925b01254e8e1b2832aa7430ff464e539f85860b141a6539d89a64d329cdc1a9273306ac1a6525b8806496a9cbc03b009a45029cac4c325394c462c49310a7270a94049539182be4e3e04f8134a71b125c09a876919394e2e050938989da131a9c3c201004d1b761bd888d0db94e1602a805706993d5e0d18f56a70730342c05381821a43829bfc01d04354df6440885b04913a26744914ea27718ec1428275227601da9bdc4f1098d4de622a915aa6ef215c41d53758076019a9b9c10506994dc602e834ca6db12c49b6536f8226298a9b6c18301114dae1ff8c9ca6d302248988072a6cf12643cb84d50a994d96321914ea6c70ffc470536186ca04629afc49d053e02029aec8ab25914ce638a9338a6b7027c06881f9004d4d66068872101a54d5e0cd9292a6ab3e149a9d23925254d462d0854aa69f20e44168074a69b191c9a5c6450df14d260c98130a68f085410c85d9065502e60108099042a0c4c05c48b584fa18fc93f883511694d1613e927ea2af126424b854b0c8e455a9a1cf290df2191c24b53378d6e190c2ea9336a68318fc457533f915e235299ec6430d6e4a6299dc1f50bd216e299cc3670e9148b605084c681b748b419540d581b6005406a5337a5024cca99ac5170df14cce24c867d1d2f1e5c3c28f291d2e1be2998c82b106e4c8296bc17d25ad4cbe3c586f8a65b1264995c7910cf924b6419882b104620dc496528b85264a2a994d321107220b403b53278eda19f2992c82b00f11f3e20087670f9d48062e99200a64716bc2fb5321855244e298fc7ed0f454c7625982b7246d221e4798886a63748e4048809500aa0af41a65319812201541a65317897613da970c4b325c14c5632186b70d014c4e1ba86c70d8a45d2945c03b0d76096417c91e105fe0aec897928aa6231404296512f821e44ba987c4f301ed4c3641a8072a6171b14984c5d50d014c1e38c87a2a60b002c04352638f76498a981c03f052201ea980c4d9160d4b7e0298066a5571af495587bb25bd4bfe3dd8578a5fb03b40788026a5f720dc04452f9832204d464e88e10dde455637084dd0a99023e8aa808e8ca3194429852f78036019a97ac5eb08cd4bce0298026a5e31dc432b52ef85524bb441c808aa5db219c31d82a9115e004413851518552454489452eb83d203e405a486b90d609c2974c8c90a594b9e8708064a5cb0b2c53c486b90d622d2971c25b05fd4b860229152a5bf1254356528183ea4a0296ec1532335185e30b881ea5b7099c17e52d98a0222d296bc2a5012d4b560f98026a5a705240188078a5a3195c967c4870a5d486e0a9921aa59b17cc8d052cb8a2a4aaa964c4cd08b94b1e3dd881aa58b041c1285271808249c2961c90b0d254afe0298068a57b221449f52b98a022222959c03b04b2019291fc42b247d4ac60158072a553042448d52a18582024a94cc5eb0d5d4a560228088a51748fc0325289851649fa941c10302160d32940c5cf0bce16e2920c2c1012948de022808aa45f016404b521b813e034a11ec5ed0479473627f88aea32701d48b5c001011544a631d90b3855209ca606c767080232724a2c2b1227124ce31b82b10d29098e02c924884a30944131834c92630164048492d8116002c138492b81ce464a491c04d22d5246638191cc922f00e492049158e5248da2f0c7290bc1178e39485e28bcb1ca42f2445d88a21172273c72b09cd243e39591288e771c9439d47398e4a1ce239ec7250e7913a639584e88f671c9c3d947b18e4e1ec218ac30306290c5e181831686370c0c18d441b87ca106a473c153181923861869288913f1284859488d913e2232431c89f10c5212e44f884a910b248c44248959246239a435c89510d5)))) (q (q (ReplayFast.packedGroup 6 0x24ec44c89370f6610742c4877ca5c71b2497155919206247aa94c4b32a51226e37e889aab1f1e542a5558d868e0b42ac5c7590f6556267ef958788f6401aac1c7590ab21eca442c7152b0511260238049110910861fc844885670acc1ab8421048956161b3832aab070d9c3a55581a8064ac2abfd2a70cad55f649d885aaaf71e743415579a8be01d2994c27d265155de31d9252a8df115422b94b8a3c72584013502f86da1fe48f148ff86d6076447f47af831e1ebc81752c18806019c034946f25820434116834caaeb0b948b68076aae71c4c22755718f7e06742be48db91b61582ab7c36f069955b61e6844aaad70234ab4d3f105c1559e20887750fd155960a18076aac7160c2be5561806e546aaafc2df06ae0b82812d025050e39e2aa0c1792a8155760b18082aab70a1c0a68076aab3093c2f791a08f371e6c37c55578b2254222bcc5110af1555602c8026aaa70c7412f8214aaa317cc1a6519582b64652aa7c2a92a9b543c9f882deaa8300fcaa0554b85520b7aaa4c593096d551e01f829b00fd551624986b4aa87068c04f938caa830a6c041513d827e44f2a21c63f288554fe3c086f8aa7b0164498846902fa138c2b0553b80762152a83c0591176541c48584870d1d54a6a94808aaa734ad429755378926009aa9ad053210e54ce160943a82ff011c0bf8088aa6339e41409024aa5f027c96e8517233a54b69ac84d701a554ae0be8409038d233e00988ceaa5320f44858694aa4f007408d846aaa4b1f7434a4aa78c262a9aa91c5af0be9236e46d883f011154860b6829500f5547e24d816321555476051818d0261546e0b6807a9a5f05146975519864a0852a8bc15d252154560b4843b07c1544e12681f30429544604e810501ad543e154808aaa1b096417f550b8bb2174437c48d78122024c0be82a511ad5426a2f945aaa0f22ec45b890b118e158c2af817d09c6025c23682a50bba1a5aa82c1d11261540e2c29501894612daa7fc43b086e1b42a7ec4a5094641faa11c48d284553ee3bc863724a553e61b280cd022d53de11394f58b5a178aa79c0590be211aaa78c4a5096d4ab628c8381255953be13e8074a9db24fc3d954eb8baa127414f9314a9d3086410b81f5064e1be2a73c49d054202027d2c1450b1214047d254e5828201e2a71c27f0c7612dca70d2a70ca94f3628088c7106e16249b6818300864f32a6fc28b00e9537607984f6a9b7175433f523b80ce11a4075923aa9b3050c986c52f261a2342a6bc51509da029c26354d5833624c2a69c7930cfd534621894cf84ae0bfa9fec5090b364ff2a17c353285d243e071890ea99b0d5439d537180b64dc2a10c1632841532e073857aa993008400b80d69de30104778821ca98f09148ebd1d70e79531664e81349713068c64e4b7d9712116c5be54c3a19252f483654c188aa125aa5fc05908d152f623e8e10a9770dac22454b981d64a72a5bc34306660462a5ac73d11ca247a956d2ad02694dfe009937ea4070dac9018448a967472c18d536b826a4dac09854b18042086aa57d37f00c952b61c58adea6a71b9c36f9352a9572a0422d8a86a9532c0422d8b0ca94f1c0439d54a58a6e1c643cf54a38ade101c3e64bc9893605e40414b5595c62be41c48aee87530e8c1d4839717d92d4e5aa8bc316a60e245ab4bc396aa0e341c98bc2978317ac35782c700b213dc2364b5596aa2f041cf8bc8a92f0c3418594969d7f427c836846f21912f4e3c68ebe979705c41ee4bc7a9462f4c5e383891795528ea518bc9072a2f0aa51c38f07422f02a50d01d05123f6aa4fd49f211611f4825549f88e611dc82c4d4d9a9a11bc695549d81d20394013549b894e022aa48d49108f61204623549198ba520623e8d109bbf5204a488ddea93305c43ca8548a92f05c421d879507b53ca62e68f28a92b03bc01354398ea250e43be893d920624f2a49c4a70119524623f84792091523e24a848d0d7219f29dcc70327715236445892ea9171cc439786aca91311d42389058a90f016c235548580820342a41d481290611e46fe5483a116520623a84811bdd51fe23d8475209551f6a3e8bbb0c2230aaa3ec6130c1a2ecaa3dc637094a222297dc04525f620aa2b2c17d09c61592a3cc28b0cad51de01b8066a8eb0524a2d91610a5951ce02984688a9f140425188ae8a931524246854ea8e3100c164530584fe0aa4170886f10da219c41b9305279151be07880e700cd51b60199414a8d700dc9d7546982f20a540404273904609ca929d25300f1519e21b82faa8cb05648ce54638a2a064c2bd5461831e4a4aa2fd223096d4be697c8130863f043418f80d0a8bb18ec13a545b806205240395459806601ca328c451006613340a48073105620bc4188889114a457c328845c9163218445844898a0212229d7c49d275d515e1138605048d515610a82190c422442a29c7cd0f8e0ccc37087488d0f1bfc39b467f8cfe123c343545188de11cc6fe544f8d42513611c85f6a897145409947ff8ad61ffc3778c3090bf009c92a82330699108642f84208ebb1d743af8496a8930fc43d854478026007410e5445858a066404a5443855609caa20c053249150fe24d816f0a8d45de40e881b0e1e45daa1ec7030e7950ee02c8092a8731d443d854379f261dc47cc54358fde101435182cca8671b7c37584dca863) (q (ReplayFast.packedGroup 6 0x11bc74055638f56558a8d6c46f08fa5a5cb508dee916309fc15588b129c60b7caaf94f7235a515ab52c50f0a995a866fa96a12d47098474156a188de5a5c74051a18bda4682b4fc32104295a7690e886ea62304fc988569b813e0574a425311899a4c42b4cc50f02654cfe2808589267d587e28a961ea5870c9408a48b1855609fc31b8451095e4b0c34985030a0a2414486921d10ce21cc32a914d2abe0b7c2e085bd03de22c412356979bea5a5602c846b0bde098ca38c93128e250eab48c2ab0d25424623d8e0388de42726fad6911bea5a4c9608e0308e211fc6f64e03a12211cc70156939d2a11c473f4df588fa11ec2378df51d0e4b06026803725264b0471d5691ad2258ecb275691ac765a32a70d4e12a015a3eb27968d88fa5a2e23d8e0ead131a4cb43c8d310d95a1646988f6ad0711ec75056818282071aaa1c50f2a854e462879390acff1654b3ec413038d59ee0a081471e5559e6026803b24a959de15e809507f20bea9c3c213270d59d6185830f043959ce12b8321042d59c6b218135014e4d32b37c141029a3ebab36d16100f106a602a81a8928306944a0566b864a05a4b34c43707c14c6e24684950d05496e020925b042e511c10e824b04ae59841879318a4b70c2c190931b068e015c92d566780b224c40ca925aaccb1cc4399805908d93cb60c7813284cb0a4c36285d504b6503c10b830b04c93c96796814d02923c92796cf89028e3cb2b31c4bb09ad45560c788e70a1e05648ce81330036029cb308c9d11c24552b30c2bd0332025ab2fc4a5094237e2132d65f05720af498c843d04ca0bfab2fc093012a0be402a819904a5250e0848942acbb12842518df2acb70a5cb2cc79d0cfd595e2c285911fa15956398846c9247115402692551245594e14b957aa68712649a1565182864c42b27d0c708fe37f2b26ce011c0e4e96280863f2749592e36294daac93095cb10564788b614cab22c30b061a0f7ab21c311061a04d2076c0ed01ce5212b20c58d0b2e4442b1fc091033e496ab1ec1a5012158ee01d8922ac6f027c0ae9636ac73027cb1bc041064a0362b1ac519266958ce026902caa031634a805631894a5522b17c48d2c5b1254342562ba44653bab14c8b92a05550e94b815f2a85589ea2f8072ac4b066c04a56238032009410a5621863a085ab0fc09f026d5876b0d846ca63348e498c561b8e6603cc1a6561987b2047c1f0540f8e62503ab0bc4990f3a05c47ad524b895e492ab0ac43d05fd584e3d68b26ac23168c0f3560f81ce0452b05c5bb0eda19faaddc325042d1a2e242868aaa5b03bca96552f82a654baac9c7d52b2553ee14694faa6b701049ad515184fe4542976c27f25d9464e8f395ba8ef71c143bd4bc3894e464a20ec7e108390ea61d48bc2a80b1264a0255718526582a8e5c355239553962cf9570a81700aca72431f80720c7a987c6c528154c2e02d930ea5930a4c985512984fe44a248cc03525910c0e18189188b6f16dc3b455ed893a57b29dcc3f92771544601c9510ab4b0d54ad255138076544aaccc3eb2b31562e1f7958aa9ef1814a7b54998b425262a34c49b28d150f61aa943ca597064c96549158c0a2452a0ec49b2839550624d9540a863200c90452818e3650c28f9c649250147b639991f2965b1c448f64b2b8c7e09d257fcb2b15fe1f84596557b893255eab06c43705fd44de01d913681b7036c10b560b84ce1b1401d85d5043219fc3c8801d241f483c035560981ce06b26dac50f1b69483e9048632861300cc1848303241e5162b03c41705c158161fb82ceac071b943a455f18f3a57c22b0c5010ac14836029902c8ed31da4326468b8a0216143459503241a158ab00d46d2bff20b4afec8b92a9157ce02095f2aa5b03ac278952cabf700e4033521b8072042490d51efa3de1ab2acfc03b2b3d57e60188072abef16742a35519808254629aec03326ba516aafac591096d57ce19292d525065212907d20f105d4a5e0af9296abe3143c0b2854ca58b055c1be8191025d09461288067258a01a2128c051009e44bc128806cabdf064c28a8157026157b6150807eabd71404a3a502d807240b2af4c03b2281579e94994711c7557962ea8218abc70dcc3a455e1aa92488cab255dfaa3a0d3286dc03921b54fae45b88371172219c15493eb2a1d577606080268a6b14d424b55db84a60bfaaecc0ef08d94aee96a92baabaf01149b655d58a0214baae9c827125e1df2ae8c497250b115c94255cf8e261d12254c4530a0212a444455cd8ade1f2aa08c51528214f3625893cca843126ca1048db830612c42c4850111b5572e09995c9826e027c0bd55c789620222ae2c03d010544ce15491332a1d570e28093a4a773074ca5d51cbab4a472c9dc55c1893a020aadfc09f025d4b5622a805d25a956f60758114ab771f348de83fb07b956e63aa877cab6f1c2c18c55b58aae243aad9c721019a4e8a3bdc3a50ca61deaad8c6ff0c1e56be1ae8738ab5b0d7ca53558387de560a080c0e1020156ae4458874ab5324d4490873a84930184124489d87fa0b1a20ec35b0dfa0e3c3aa841d113a1deaad3c627230956963818316ab4720141b6914aab43031c08a54cd8e065332acfc259043156763aa837aab3710143e655998fae565e3a887b2ab2b0ff435852fb894e4bec95855938ea20fac43a8877104a) (ReplayFast.packedGroup 6 0x11449ab819b1c260ab491784a528f60a9427f95628cb73afca618d5d2c7512d62ff82632e4a349469082ae861311f423d846f1c1e3564b1d909c855f013492693548357313c01995512e96537c419890b08de06ac7d0805904c611ac7e185dd094a5a420d5cc4f2aa25d2c4a0803329be20b445c950108fa20cc0d590fb094a515a0d5cc4f2aa25d2c4a088b100b2599401994df105a22e423e8833104648cc0d594f12d6106ae62795512e96250401994df105a22e4a80847d106612d42c981ab28ae43ca0d5c5970b06313caa8974b128222c402c846909e611ac2ee803329be11f4419890b0a120abc0d591ad0a0d06aeb3280591abe44247098f6d27d206ac3df857c855f164c25a8c4f2aa25d2c4a088b100b211ac2ee803329be20b445c950108fa20bc452882b1066208c485924724660a2c2ff84510276196c184845d0b8216f4b5e863728f60abc393868ead7b0164b3296b19abe384c130803b2d6201aa32dc5830992116c9d4865b0eda5af42a448b18066537c237847d106617fc68f8d23116242824a0c5ff08de11f4b92804d0066537c41688b92a02098c84d8d211a4a20bc8568833104648cc145826100764e640358f5301f204ec8a290e303da51749e28377054a14544a056bd834a059491796bd20855d2e627827d2aa23afc1319105094a530c026846b0bba313c01996b900e95546627803300e25d2414594df106620b4923890b117211ec23e846f1c1e3efc84e804d2a0211acba590f6a5774aecaa8574b8bba11540d2922f054a141cb03910122061a9c7d4849f229d4a460af9290ae9311ec87f57478626085aba2c1592d315d0e21d815703c95d061fa83bd11c15cfe22d80b4ae7b05642878f2ca4a705243b89252a1c716ec22d96a90435313662690e29eaf3d5c91756b9ad7220cab9dc41703955b0622c81f5004d597e2c784170391313623890948c7b18f428288889893143c09b47538c6e01d4419882b105a242ca3d88b90d1e154c25b42ad8066537c41688b91066242c919882b0516313462484512cbe37e425b863728f64ea432b87530b8216f428e8df12d8237cc2a9850321621a3c23182ad11de53d2b60c4ff0336558c152972b00365c5a8b7d16f29bd141e2529726855f18dca6f8833246651e43a9882f215a491c145813b0a0e02d40e080ff01f60b8417282af055a5b02283c09b0a0d5ce61c782e0ae3f0d841a6461d8c3a1b32627cc4f0f5e5c7ab9bd6af00b24924b27551b807e546ab9ac05908d65ccea1d823928e15cc600593c4ae3f5c7c747572f8142135ab96c59d0a124a923a0c6f90bae1d02b95c19b012d5ca635186ab0c555c7e627971f0f5f00fc3d757278c6e1a4ab92ce0f04c637ba2b0c4e302fa1582b91d29d0b01546e14d951aae43080c06a571f989e11f423d846f1afe32146418ea11d020134b8ec46b126217bc0cc81952e373c0c897806cae3322bc4824741869a087c3a0862a859b1fcc1665717831e5192b8ad5b306561c6c2a4485f88aa50ec49881992472217c11c9713a3da11b2b88c04d26e9493601d924cae1f0fdc223570d87ee0b22939c1ed24e55c2e2088fb8ae1305f494b44bb897630c4068570781fa3d72b82c02129095c0e409844a91670fec3e641a38082068a283c50711655c069e888b8ab3318ec1419598adff164c80156fd8be611b227cc7bd09f15bee31d827f0cad5bc620796f0adf316146de53ef8a124fbab7bc2890ef25bd631b8656a5a30a243bc814525a15bce3e0876a8d4b1a940e356f1855609ec17056ef804208729c7c15b271d23ce4798924adc71d0cb7156bd854a1a62086c10d2d7954ee0f9821aa73300ec130804d00d654ec082939f012e46849cc56ed87a2086ab75c8f7000a5ba68b493c8adcf0fe41e68444adcb0aac56a56e38f76166c40e56e18742472ab6fc86727895b760518026adb70c2c187821aadb3164c80756d7924a23a42e256d58c7e1a4ab69c17300f55b46185830f0dce1bd42ed821aad9f00e4082809d01a55b3612e824d06995b2e26a86f8ad93057409a56c784fe45148a685bb03da5b1610c821b064a0a8ab61c5bb22895b06440885b048d5afe073834cad7b0c84a42469985121a62458d247094a515c2c688b0ad7722ecb5cc90b2d215ade7ab9296ad6b163492753e9922e4fa423556b387fa0b2242ac03b009a21547ab56918c7e5a42b58c46901d611ac2f784550c7609fc8a286570b761db4b588115069a06ac91782a5279207b401380c104355ac6199837306d60b24319922f0d9e15b42bb8818ad3f00ec12e969ead47008410a555188d211aca9d84f32aa14aee0d58df5858a48ba0d1c15f252e027c06c819f03464aea627cdf52d4659946278c5308e63472627c47d08de313ab51cdf51a7a1ccc398804d08da11bc692569785122e9a3f3c1a50fcd56663b98656a28b09fc8a2557d9a3611c46a554578c6e242c923923304fe0aac9d486570d2a1a4c16f82e12abe5664abe9456a35b0a94a1d4df59bea34e423e847b08de31548d68c7b2d4634a28d6c04d08aa495401b8c829beb5a5c8d68df52d5f527ca288decad5b0aac34a5407a80e3e92aaec49b2ab937d66fa96a3235a3a3ab55c2c50356025ab54c31301794ba62808589027e1334974421f849e087aab1c63711722414a7895630d295a9e0518136ad43))) (q (ReplayFast.packedGroup 6 0x4d49b1c0a70df1094e12982f8a4d7452c3a487130a99220e94b939126c6196a1bcc30b2e3d03fe02c824b0be649aa07dc0fb01fe0de444157698d925d92bb3c7432735468602b91a0aecb10e417b576390725d8641688b0aebb03e434857538ee65abe20983b4aafb039c08848918f5622443ed87dd162134a6abe847b08de34a2704c47f1c1108f611e93972d5e08f296dc4430d924b6a992d3a5029a4c92b88c1532e210656498819506115af63b996f4ac930a3cb2454c786ba531ab57d1b52d37063c498566b88de4282aead0c508de426a92fd0cb08fa384a8dad4512293527c6f7509da18a11f47064e03886e497a629c6bf05f122ae96988ab123109461288c5308e237ba629ce0f04a311fc239909c847b0944701823d219923ee152892c847b380c629828504a259ac47d95e9217e4524027823c91f7096c35f80332d5e17ac89f92490c7618b4318801b002616ec99c8215051e40e43b9865911f62404452883508ba01e42648139028e03647ae4e0398a6094423d846f08fa380c851d1031c2a51048514e0388fa11ec8da8e031c1d46d6142803308fa5d4c03a8833246611bc62986bf04b657548d582a50ee65d7421b8d93851e0bda11ec6bf04ce478469e8d39069a43848da823c98a7314c6c990caacd75af4b274d9398a659ac31b828500664e8cb4d8d92acd7314c142966b1dfd314e23d846f08fa314c70990a12eb24402629c47d050a00cc6299752aebf229c42280bcaebb3754bac902aaeb7457c298575984b65d5e01d92beaeab014c2365753ad363652ba8c6ef0f3d5d3e00d846898bf317c62e834cae9b4dc4279846cae9703e405e4f71828e411a43fc87f1ee15cde39786b2ae57014c03256c7864a5b1ab92c3c10269005e010801701b13dd60a3814d1ee95c4604f9270ad8f5c14a8c56c5a672086a037c10900dd515e14795ba9d8310dca2b42519d820944701847b2d7b5ac4b524e039c065ac602995e89c07380cb52d0c708e2422ab4dc03b04b201a40298322ad2b1cb4397881cad1b18ec142803322cd59aea01927e9d833b04128964ea25700cc8955167a256459ab26d64d03d54b3615d92cca36b47848da564d81ce079ab1dc28f2cd5554696a834c9d830944b464daf87422aca629c2b72ba9313e23d8f1089f3430c2668f5c85fb1b242f584f9290e36bc12942518d92110c12d82510b422f4c17e803b25b6543403490bf2292469c95f82a504f20a3c00d832b0646594410d85cf189e0d1419d83fd0806438a627cd3d1a72438217ec285189e365417e8c5318a23b0470386370066381c9d1c4b322770adc496c92d00e93b0612d96af09f31b2489d42fd806611bc17e82850066575415b8e1285fb096c36482851bde315462b95d50bd6492415294870c621acc02e84f884a3096c364844305fa00ec96d950d00da01a48a492bf051e042400d805104a20b441a2833b07fa100c760873f2746086c2e790e3ac6a04da191d2eb1dfd0946038864f0d920bf424f803b04b601a4028806d0212041c07c84432a1a0a3c13c92db054a4afc8a490bf00660afc128965120720c8c3bc814d00f220cc4179233215a438c31d8658a1c716ec871940f196e0d32128d2eb193e328412852eb88de3bca17ec285189e58ecaa8825b0d92110c17f82fd051e0a94b4a863b006611446ff90390ef2053403c8833105620bc91988232c9a42b432c93c50b3e50440c9845b001e4bac6d356958886096c36482fd054a594601995d4ac77313caa8844304b61b2417e82a505fe0a3c01984510c7657546ff9039029a01e441592cb1c024ae625892b8abab129c6a2c075106620ac41188371a8955466278d949a8b5cc40454323807635046a2912f00ca4b9c00f874306ea0c8c1089729102e1d743d351a78212469aa7dd12f25cd515e14782fea7f30534a7d4c4fa7f20a1423e8c4ea7f311f477f53998bae1c6c10b4c4f989e096c364949f1a7a34e489dc5eb249218c4a43805d0e860d346d7c2bf0f7a1aca627c03300ea20ac23e8837263a432a458c28500e91c9e39387290d1d217e28781650a951d4e6d784cd1c311a46192969a8cb7057cb5241ab8c6e4fe204dc09b1fee11f423d8dcb1282401a05cc0150171026e0d590c90cb606acb9b8c4f0516196c04d81ab08a237f4865927f0c6e20cc415847f2466491c48590c728f25abc02c846b08d21a4486291ed2b865c5c86146918bba1db4b9582a505c21a4420487ab0fae43342cf881b0c36206232dc09b03565c440838309211611c44a090c686130134926803b26ae1154b32967910bd026e0d5809b2d5e5a54b27409b989e00cc0d58fad2192537c419882324660a2c026865b219618dc9d49167218e00ec130830900d63d7407c809a8cb706ac7d68c4f006606ac86494df106648cc8a2803b009a313c01981ab2192537c418915f1a7234f403885bb0b7e116c863826100d603e404d8f5d2732245c862965121865b140f996b6813743242de845b0b8216ec01994df105e42b4419882324660a2c69b8d3b00e204ec05a80bd001e026c189821705460e1c8d593c522760a9c3aa86dc896b491cb7843098076432403896c6855b1624aea41ab861217fc0d58c4f0066114423e846f096a196c14588b11282384c1568e0d094a016423585dd0ea525060269136916300cca6f882d1056) (q (ReplayFast.packedGroup 6 0x3482c12d56504f25a4ac11c17d2c3d6016149969290776064665883b19c95f4e9b6817d304120eea35981728d6315414c97d31932164c2538d0d252a20ec42b913d1962570601e815b2b815f4ea3582992922342436297d3283a545a686c30d062205f40c198051a1960861868311300a358ac0fc25b2edd5a4e12c9692b03b605c68256458f3a5912c0cd81919c9606e24c9378b03334149cb981788fa3152c0accb508de32c2c09cd2d08de3452c07d80f189611bc6235811893645fac07c47d301b11dc67e580b807e009aa14c2c10c8650a2979c30f06221154979580982c65f52c03c455061e0c4401c92f28fcf14543f358058a2a04dac01c1652fa9600638495b8afff2bac570838915ed5ff653e8a7b071229fabfac11901a15f562879642afa705e43ce82a12c895d86069836501b14c961409324ad170a5c12d85d52c960f4c10b534b89324d2c3cb867eacb30a3cb2c55ff8ba64d0aa8bc25b05261754b2582170c661e5cac241a3af8a068c9cb9148a46b48d4b458de0a46b11f4b274dd788aa027ca9380268387379423d8e1a8347070c0d18dd7272e35fc0e181a31bae48d2948c00d28f548d623e8e709baf4e5c91a95ff25225d8445c882d2a2e375cbfa5761894a5f52affc47d094a57fc9489066a46b48d4bb097d3117220b49cb97f502823752bfad45900ee0a346e857d3a72e5fd2bb0c47d00565d84bdc41a383465f1484541a383465f4abfdc82b28d9263e02c96650496095c4c756c9813e0e04b6441a383463a3abe4c1452f9148d6348963722f252fa4c7d39b01211da63c197f88347070c3278689272e068c24f898f20b20164327923508d617a422a8515034a587c3b48496931f18dc2d2868f2ff6417482d9417028620ac41895c322be263c7d2815d20715fee31b8451213a430ca0b95c310555fe640f881b0e861efc1a641a3a5224a5c0cf9391061a5994a5f84f709a6068abfbc28d2d7957feaff9416afeb54047065761aec222e2bf9c1a512611a3e34790c4afaf16cc2fb57678e3e1be2715d0d70b12437a347c5892185070e9cb8e2b03861a3c6f093972d155aa62408f488d1f1a3c71581c32c9f1204835468f88fa38aa0e1ce2b272e070c6f093971b524e5c8da97d700b259942528637247a20cc41694bf08d6242c45c85dd0bde540425b97bb0a0e1a3c2c182a50f5648bc079939718aa427470a91912c9d070e715949f08fa3d0c0e18e70acf704fc73941c381fa0164b3284a50c6e48f409d8833106220b448588571172540425b97bb0b0611ac2ee85ef0a0e1a3c15287ab245e05f40e184091a0a41c4834964f8d925d9c40e4e2b9c56416491ad3972c9d38ae9cb8dfd1d1e0a147154b3789b22cda715ce8f1c5641640158075105e42b47ae813b00560a3c12d863701fa48d42dd845b2d52085a715d3971bfa40e4141825b293e01642359665126250ec0be82a52c7a177481c86371d1e59eca058833106248cc485882310ae5af471586c90d2612bc86f4e2bafe616ec32c8e2b2e0e070abf9c633219a1d0c69c963e9e53174c79457f18bfa18b22fdc5fb2a46046c10c57ef82b64c0abf6d40f26995fae020828f04b60c9406c80212a315b4e01e96d2afd311bc23b8de0ae2b0d94b8a57e7a3ca0bdabf2c1a5012d5f761428654af8b5f1423797dcafc71b1cbec57e19242213abeec4772fb95f7e2c99508afbb4e5c6f052e3851e4b8a3cdc4990f355f6e11f9768afb31e4433f57d7a72e35fabead5491c155f4e9cb8dfcafa30694b0f57cf813e5b22be6c77920890ec63b983b0af970d7412257c98ef214cabe3d3a511920ab2be2d3972f87514482c57c1800a4f12bdfd18f20d94af6416923d1e85103620692bcaf7b0ddcb9e56d592165b52bddc597096d5ee6a809068ada70a54b6957b788de11ec85c4d1d88f611c468e50b788de11ec85b569380765dba743d69308de11ec74356a5a1225a9242fc29710bd5dc609b813102ae327242fc6c72ee11e6e3ce885e8f131e243cd56418b2659028dcc595219d3e2e37491b8996f3e2c81c48ab915632dabdac36b02295ece2668f529a4311bc69057b182d20c941eb57af89a6028406952af89324aba06dc11b01b50ec620983b0af5b5ea429e57aba7c604d2ba5c259119e085c95983132e955c9610b853d2e495ea612b824b06995e9e0c8837d2e895e961dd8136acb70ff45e5560d82e210dc14b879d07c2596c105960c9e433c84a208ef6af47029c26e57a185ee5e7619a979caf3f085c29e94232e495e7619982d0af371c3c3d1579982a604d23d4c7a902613e2e82285970b163e2abcbc0392d9e0364188834caf2b0d2416855f78a1205acafb566d80660534b3690378eea40dabc8c49927224a5c1ff9790af2706841a65791acb6327447086470cf95e3e14b94d2af1b12542a6578b894a3c829d1c63f27455e263ba8532af0f027c0a980d0af03096cbc056598baa5962bc2c8e10cfd5e0e084806caf031754a2b577f8efe1be2bbec79d09321a12bbdc6eb09ad59663629658aedb20dcbb657798b7e431a9c0c03900d24e040365777a6721d24388821aaed70fec358567bacf640e215dc2bb2ed55dd60ae919aaee71cc43968630a74700cc9d1577188720bfabb7c30b061e0852971c43925c55db694b817d22b95dae15f834c9baf05040a18dd6ae3f) (ReplayFast.packedGroup 6 0x23c3d8886f105a0224169833d06760b1c198844d159a1a9429747b190da20dc437882d036a31b45e18c968d4b06d40448417037e01dc649408f81120b4c0da833d06760b1c56a81b915620a8c17082df047e023c29786a52c0e164cc018d668d4b022416981b90da606d419e833b058e0c3c1858c6d19a6325c66b863b094e1f944968ad70052188410d452f83720224297841719a614ac64b452f837202246b78cad0a57129c9f584b6811f022416981b9036a0cf419d82c706162b2455882a3070e2b54aaf82e10a5e1a241868acb07ca0b7c3e886bd011e090c352852b15a21fec406880715b62b5c56c87510f62569443c893e8d4b30fc23a803b25e6331a295c7d10d1202241868acb05c20f941c38ab106162b2419d833f037e164c2958a79035a0f543dd8ad915b61c24a1c408f837206d40448cd11ad63234654863b094e24b49f58005000212dc0dd808e8a5f1b3436785ff0fa2472c56b88010fea203456c8adb15a21c24ac983168a570b840dd8a90837332d4c0187eb037220b445c852b19961a9429747eb996a1e4c295830d06161fac1ec84091abe06e441992470112316c15582e08fd70a7465a46a5894a357a295ccb50a561ae462d829d158114ae65a980301120b4c19d8331089a316c66586e7037220cc923852b0d6e1d1c6358d61082e0b94309861117a219b460a452b8d4a332c0dc882d117214bc25386430a56316c04486f106761ac435787ab0f9617ac63587eb195a025402c857708d11fae41988d9248e165c20b87eb0c260b92352cccb18c206e441688b90a5e1284253883110ae14ac0448d331a4e1a9464d4c6b999631840dc882d117214bc253883110ae14ac0448d6d1aca32a4352c597082e050c352452f896e55242cb8d668373318465a8c5b03720222295ccb518b6332c0da8089054a33ec3b6879d1a12165cb03886f248e232c45d8d0d190e5524241852f0a5604e409f84c92c7231aa686c0891996316c1528d092c0e21bc4168cb503730b4c03b8139053a06e2684ccb519f61e743c9876d18b6332c0da8c931ace164c0a19565106220b48af88b90a5e120caa44cfb98c232d462d830d061633ec03b8139053a0f7a67dccb501120a9462d830d061620cc92382e108120a741ec4cf388be11d4678cd291a21330e9f882dc996b02246658cf7081e0b4c65a833b0662111462c867115f132ee022950e996b33dc0448ccb18b60b4c19d8331088a103c55b4c7384fa09ec6394c5b98b631860da8c8298b709f40444b3b853a175475b41b5836a329c59d8cc308de331a59dd18f01120b4c0da8b3b194e310c62d84a108de34546788c990512103c1548d0d2ad5316e6968c9b094e4facaa498091a4d310e01b86f50dce0c3c185829b043a085413085da967700dc198830d0616013492b9255215601fc4ac895725265b9c4ad8389231e026caa38cf0965f00dc03f41b986760cc4186830b07ae0f7c3c9844c836b0224169833b066206d422286f10dce463c0dc8cc319e2103c62d41b9a31e0224169833d0676026c163808905a6463c04d833b066206d4222847d187e310c61c840f18c106d601f830b061e0a6c10a821d067a0cc404482d304d617fc3128623070e0c2c591830315c506c60da81b903622dc20dacb3b036a2cba630c2a91599316ec0487a718b30c341858c5595be2b9c1ca8afc98934fc434c4531890e14c241dc6f50dce0c3c1858291007e30ec2ed821c81133394c0c8ccb107602246514c3b852200fcc0f408998b202249f18139187620ac416883711723154253804525f64db40be8c492a92608261dc139247a4ac403b8c3b18c205741468c4298930c341888c4898b332bc4c0c03b25e50226641808910a70a44b49408990a620dc65a84a70112316402297d3252902266418cb527c6214c25386f10dce0cc4187833f0622056c0b081110f4e0224021804b008a312c22a980a811320dc186831101124db40be813709fe145462d8cfb1ad232ec31d877901fa26044444853996a320c42988c919e64f8c6908c5908fa3422690c15b02c234846b18cb108fa30ea6b1c5931ac6343489e8c469ac7164c23e84cd2f92310a690cd1508fa3182679ccb519061bc4373803725e64f8c09c815b02c21e9c69098153026164c4648853061633cc6868cf1038a1de4be480af15c933ce2c9846f099a5f246794d219a4e11bc6844cb5b012320a653c03725e532962539548992b22dca784c8b82ee591241dc83b19ca332cc0c8c95196a3484645923d105a22e40be830d062204dc28a8d63194a540c6534d63894e060cbef8d62991705f4186831118d2060c09b8515191534866418c951a424f8e19d833f061a0c4409793e32c853486054817b052e04ec91e883110ae20b445c882b106e348432186bb1a0a328c253808d195e11ec15292991ab13486690830d061632946558593094a5eec0e38cad08121e4c1ec4cb599ca6064665883b192a0c34188850f026e05f465a8c83247a20ac41b8ca31a43129c04682b71abd32f614093a2996b143cc0d8caf9a42341264ac30d27ca4e4424c830d062231ac64a84a72faa143c09c8165026e32bc0be828100ee20ac41b915d011a32d415b937919794f966518cb9304e4f946238c771a1234340a192faa7cb609c63b8d091a1a601cc128cfd27ca20aac13d81d300e))))) (q (q (q (ReplayFast.packedGroup 6 0x397c54285231501397e5468b070a4a2c4a5c1d02505120a2c7314b618ef2052c2668b8296b72d6c143828d20312d6e72f82891d612d665ad8b610a462d62c0fcdd5301640e2aeec0cb2bb960061179800b03314042c295c4b02f1a8c16455fd894e57f2988d311027e234442c81c4b02b1234a0c48db808a236ac09d13126d94d3e019934f26d9603e3a291750e1e19f2008c86727a20aac00893c8aadf01347c2806700d23484074956eb01711f480f580988de40aa818c46f2061600611580268b6316c401351a581864692bbfc7630f8d574622893a4ab8b1334a3a45cd8d861732613c22d059d2ede731846f1cc9174e3df84030af917362e6934d0f16174c33f45cd8d021a0c2e985cd2efd1bce5fc838918211b8e37986e309ad2ece6138bb30c022eda613c60f0c12309aaa3c25120d505ce0b995c4a833327404f851927194f6628a9419271e069caa393d88cbf1e1432f87972ba15f860cb819d2d993256a3d8c94afa70fe422346518a0212c432857cd897e12f409a55c5893a0a84ae2578fa91a0deabbdc22505aa0912a33c22d28cd061e07181872fc21cea211c30b06c60d3220fc423065a107a47cc8f920821dc481d48f98ee623e25f6c3ab07322fb25f8c38b074a0e745f856df866a0d1c08c53ffa6da4ffca804f3b828604ec79d4fd985023f629a8c49926a1468612791a0ad6b06bcb5a56578b26595aa68c28f29a1599eb329666883b0f9420e534188a64d02499c4b312654ece2ce96de8b7317442dc4d6f86da35ba41dc09f27651c368c7883a86a71c341a9538b8a224e2ab9dc6c72f1d5cb60ce972cac971c4cb3153958526592a077c0ef272933260448cc89a9f24fc6a748d7895e235aaf9c1692be5541e2579506a9d35b6ca7453d780824f5a9dac49527694bbe13f92eeaddb1d8c24b56e790da0b7ab70c09f27662daa8e3d1c728b15b7e284943ead93155c81e56c3896220dc444800d26d94bde03692f704060342a22cf85288a4c629f4c05327d15a7615f842b05e93f66142827d1fb144ce00080052265325e64b8cc6acef014c89b5645a31e24f2b1cc7bd103557fe2e695fe8b7307d42f885b8ac0f059c9814253a542015416086bf2cee094aaf5d1ef058d51e631b9478a79712cc9e5513b850a44eaae3c1e303ce0dac08b55938ee25f3297bc01525ed555622d8ab8a9cf4ce406854c5adda08623e4c6a3080a1f22a57c015003601a25b2cb6716ca5b32174c2e91f555246738828520d9306657f8c19295e1f6ca4854af8fa6306aa48c7e11865519e201961a97c3116c83546f7867e1bdc27b42e785ce0da4b874bcf979e2f843eb8be2a87312b4aa653fd893a2032661c2a91986543a353c6a704725f5a9f8c5192d91472609d91c924794d463c89350a7cb4c6c2a553e3a89609fc1bb94429a8b0a2c1548d44a7835724a2552f18a2a5302968c2a117914b3e92382e0982f058460b4057ac7a06943f380572d660252532c11314c94b1e0d2857ca46f167c963494f929e2222908c5932a9222e4465921d25a1472e13f82a925e25a74b0350ed89324ff275bc04d012d0c6603b8833106248cc8af92cf0cb1054618c8151109a21f26b7c80f0c421d1a6b6c36d0e2220443a44d698fc25b826b3c317284a091a1a9c353015e0c6a5b5c4d9013e04345b38b65230200ec8708b6b019a04141a696cd03e6086c013871d25092dae26c809f23024d6434884d7097a53125b3c6df2ef52d9637b86e709ad2d4e5cf8b9b0fb22e2a1d4cb5307522dac5b2838b16cd2dae1ce839116d535960208325043903a607380e9012135666ac90f50b0a43326b1c7d315f935764488b149ab3161c2c590c29a6743f4862859121d916e632285b89a5b5b7c41c4d29850a4e8a693c5092421348604984030121345601d94ae9a1b159c24b4d09807608641b196cd21c25b7267dc167215533ce2ca973a99af0114ae34cd38e261d22668c0891a01332e044893f047a3412663c05908d532d601e918902ce324a656c90b192f1774b48493f927e3412649c6e70dee0c2c18884d701b13236002914c990f0a94636c4a7246d1ec628a830d06221ec2635c29304b6175410b4c618e9218aa62dc30f0616010410d4c3fa7fe4eda60ac27d274524fe49f981697a3463c6414adb82da539a566c30f06221154aaa493f807624fa564c1592fa92a463218499285524fe6ae893f08f6356249fc30f061617549e0493da72e026a43ccaeb15c20e54589480d82aa42aa16ec38905b91fae14b94668f63064c09b41b989023232047c5852bd5022604482d30372023c04d8d1501120b4c0dc808f01360c3c18587b12cf200ec22a8cfd0fd620cc9198cf304c25b0c10d47eb811e1ec404496790922318414580770272590a3d8c08905a6318414581b9011e026cc07845500b250ec2359255054a177401480751066242c2838d1704c65242047cca301120aa404746a5917222dc4168837178506d60dd84b6811f06e40da8089011e09fc297c27d191d023e0da808905a606e419e833b058e2ac4151838706162b2456a808f0a5e1f443528ad1101a201c56b8ad90dfa0d54ad28877123e1cea352c7b1070e02241698ab1061a2b2c1858ac90662164c2c686a5159a0f3c90b8ad915b6600449e958a8d4b1ec4436883710de20b40da81bf037601dca498c688a5f) (ReplayFast.packedGroup 6 0x56e211dcba5175a0fb41cd87552f1e56e2060c3650222061c1a0844503b256cc54083650222061c1a0844503b2077c2fd823b0182111c0e98b850dbe1ff454447378e6e203e46e85988dbf2a14545876d174229ca2fdc23b018204440c38b8506ca0d0422281d3088e07640ef95b3151a1fcc5428a8f18e908ee1b28111030e0d04223844503b2203c54440c18bfe221406083650222061c1a0844503b21b7a060c5ff06ca04440c38341088e11140ec8349170a56cc38f82010656221456b87fd1012030411d85fa9327264c0134a8f95021c045454a7394e62a3c53e4c7594fa29cc5458a8f951e24e63ec8938985b3f5c13f904098570b5453a4ba18e021c1c5d04b959276562a5a7c35d294d2d3681c8dd108ee407259fc611169917ee2fd8b4e8dbf29d430986111729061e36f83f9170a0d940c38495167d061e36f83f9170a0d940c3848d167f2cfc0994b5ba08209ec7304b539586183455f418786ca061c59fc1d92b412a5e2c485851ef1061e0888b53030e2a0e0ef9702830f2e1436f83f9025e512c54b9111030e47b459f4a73950a29cc2ac8a8e830f2e1436f83f9026604bcadf850f002a512c8f6818692731cdc291c9392b15061e1b2832b0e3e1c5437d8b8523ca2a5c36f83f907c6444408895b3022a06bc291818704061a120c3ca8b150a2a0c5398a8d14ea1f7c1ae81868a470fe40ef842f00fa2a045428a8d0546148a5a9cb850dbe0fe409783652b7e0cac38f8715014e00548f2944b152e4444088867d022a077c2178b5300fa41141518c31167e2d6c53b4a978dbe0fe45c2836502722a5c0ef95bf02292c7601f807a81975ad47dd40c186520304065830b2bba5b04248849328de2c72614c58d0a552ee62c2852a952f04e436f83f922222e14ad98365152e0cac8f297150dca2c2c097813328960054246807d1862155c81e8ea9028e3dba585c13918ea397a54fceb9028e3b7254bcb850dbe0fe45854a95891a15f22abca970aae2a7c2aa8a94961704e4adf4b09a08a40f42c590388aaf155c2ac8b0a8dbf0d94088844506f21b7c5844bb783a60764adf4bb581220b1a11bc3f7046e0de25afcd591a65148e2bf8b3f16be148c80c4b9980ba5bf2565cb9d0fa62e7a2d7c1f304310e5e24584910a8d04462d782d3170a56cc08882f105d60bcc5cc9229176a2b2c9b0844326720e5a565c2f305d60bc416995e9119e35bc1cbcbb918522b2c6158bb715720e5c5744c2b95860e5c5784acb95960e5c5584c2995420e5c5514bb994ea2a0453c8a8b176f0894be5835d0e02475a5dac36517320cac065811105d648a498182f30b5e40e45dc86c90d8a1afc9dc8bb51cc62edc23e92bf1aed2ed681c8bb5257e602480f4bb9a0722ee4af4902300a65a925dad041207202545da802b08fa409c76b8bbb896618dc89d4bb99bb211f48114bb59bb636346bb8d291ba12e66088871f06520bcc1788365119e57a408b4b979e7a39ac0a490469723052479b4b87891e5e321ccca7714fa0e64546490f921e2bcc1cb8ac4921f0ebc1cd8ab48eb31574487442da46a5a3c82f4111885a1b7c194830b06ca2e14088842b2f521d64a5781168eb30d945c2842d065204440e99121025d04468908111272e0964a578759025d2dfeadf832a885b0d942168b0986562e1491481d32b7d2a5e58a8b090aba2a5a5a5c72d0e5e2052216c42d16952d8e2ea863296972e1491494bb06ca2e641954b49969235448204b498eea1dcc83b442d86ca10b412c8118885b16bc21697731ab510b61b2830b085a0cac9c093608b5f17fc44285ae95af265c5a682350c162e5a553cc2b17751d661fc8c888b5f2b5c5dc85af154d17ee3038613169516be3ac85ff0b5e2d24af485fb085652da2fdc5ff0eb216bc39883650e3e0cac1098201185a0bc466785fb0d76176a5a4c73104760de42fc842b00a652da553c607154d2c76263876b0df11d665c28c29185a0bc456b8bb9176a56cc18588cf204a032c0638219260607cc8888b1d0eb2077c40994bb2bd252da3accb0d15da1f642ff8759170e2d245b18b7f06ba1824380873b1722247408d893b0d1251225c3c2f1170e41141cb8abe970f110c8c888090a922e1a888c72f07f60de2812c365022e0d9419586df185a0bc4acf81f306f210ac08a50198fbe4442616cc2917720be45da8211162d30a656b8bb905d630a4615caa90c122c7a614c3f70e6208e41bc4ad795ae0bac5914bbb985a182c5dd4ad7970a2bc46148ad715852e661fc95be95af09b456b4b4f969e182c5cc4c29976a08441788c2a9773082c1798b17176b0d941858bb505e62ee4215912520312ee65da825926c12db61418e6296bf15fc59f8b5f16da0e6481e4bb58c2218345554bb19762180c308860d17712ec65d886070c162ed25d8cbb10c2630a280cc6030c1a30b2644d7ab025d08d611a8c8899f31154a414bb3976644646154ccf86ca0c2c22a93712bb933062948527143d322611d95dc98eb14a42938b00970b0fd464e8b850dc21ba41b2832b06161114bd4938102312e1e5c38c6f1912051463a4b87970e33e40a08cce970f050c0a68cc0970b074c0ec901907ea466c2489814968b5774248919a96830fd464e4b3f967e2d045c2855d171d2d062ac8557170d2cfe5a08b3f0aaa2d1280cc36507ea0cac3708c9c9d63)) (q (ReplayFast.packedGroup 6 0x2a7c56341b998fe06e461b4ad78de22b5c6418ccb1a712b5e6708ced08f6336a563d14511ee240441b9169106a44cca6f4a9f867a0cec198833f18be16fc6234a97953e2aec54b8a9f15762b1c56b809b19b52b5e37882c1287633c4240847518952b1e3788abf98a2352c23f8d009577193c35d8aaf927e338254fc6f1153e193c49f8d4b18fe2abc5498abb00b211e468d4abb8c9e24fc63f939322e12abe327893f009a340401994ef1066491c551939305bd2a8e187830b047e00ec8e88214953f0b4c378809b153e51846684a9f953e0b4c04d8c77125e311c8d69170953f0b4c04d8d10953b08fcb684a97a72e2a5a54dcca7193611d46544a99927a340254bc93d19b52a4e49f8c508de31bc4547d81d1a712a1641b949a9503129c6a24a73894e00ac6a2492f988e603468046f18d6e353c35e86bf0de2250401d82612db616eca20892f14e6237c1548c9b08de3262539ca7318fe346c64f8d01006612b46a24a7394e631ec64d965119f929ce2378c992272487c8a2492f99be33842378cda8de31bc43738c430f420cc419d844719ca33dc4978d608953195c47b84a90f6233aa49acae507122bca497c41118b1237e1548c9e8ae315dc20380f30f961bbc27e432d8ae22f520c3cb1116261f4c58a40c18182061c19680c107920edc46f81d3041652bc09749279efe2a5c7be48bf84fe0a1472a48218066208422e47ff94f230ac53b47558ed64a1239bc7d3155d1c965c3957a8e430fdc175844c8e0f0d74309873c8dd71f4c5634685806a2464266975e8bf710a4725967b1c71136e3b29158865b0cb4a7c80c1078e0cb406687210d0a0d9418585af022a109c89786eb09b516be01d85ae87db18ec8e5439baa8e09446ef432d8e0e0d9408a80c107920f2c0ef832d018210dc1cd83ed0d0a17eca8d827f1cb917ee06083ed0d0a0f1c1e483b70e4a39ccaaa8abe87370fb4342839b01824f9c0ef85fa8e4b01ec0408015091a04d22fdc3c90796546c1968eac8a4f00dc03d442988523d1409d8f928853050c0a48f2687db0d9429381df023203041e583c9078e17ec39b852703be10a41cd87250e0e0fb43aa8a8d150e2a2ca5586530c1a42023aac14302923c8c1458f2e8e6f2b1453b852915711c960ef8685018210e42d546df87f20fdc75b45fb8a4e077c21480c1078e0f241db83cb070e0d942fd86df0eaa2a1a36fc36501820e1c1e583b7078e10a429385fb0d0a0e6c36f8b051652116c32990768dbf1bfc1b280c1070e0f2c1db83c70852149c2fd86850e4a0a2c32986df160e2c947f0860d0db60bcc39e835d15591c9629381df01821a141cd83c920ee1cdca5545fb83be2d4c5618abf158a2ae437f845b0bf61f4c5638ac10ffe485c55d82f309722a84268835d117e247c39e45fb8e4a2b0a293c42901820f1c1e483b707960e1c2fd852716a62b0c55f8ac5157a1f7c392c9270e4917ee06083c907960cb42fd4927ab221a1a490c2590b3117ee342839b0bf60a1483b46db924a247c47488bf0b921b6c26845fb88521a141cd80c107920f2ca5494ab0dbe17ec0e98755850a1cde342839b01823f1c09d83251ee517ee1e483b7070e17ec32995bf28963dcc886813b1f8e434c21b843b0b1609f480a45fb96322bb454c87df0dfa1d5411d948d0bf510a638a872d01820d9418588850e9210ec214811502320de412a93808a4f2d64293873717bd149e294852717ad237e060836525852236be793f126691cde2928bd88e4b2b1455a8ac30dfa56e2383c32501811b7e583845b16351a161b280c10d0a077c96145af849a16ba342c0c1076e1a140e997448d0b03041e483cb0d0a15221cdc36501820f2c1db83c9078e0e6c961468586ca033408a45998076233c03443ed84c2233c89b439bac5e074c099437b8b124c42196cb0b1d6108d62c9910a8457122c249868484432a54b16857c830f0d9419281168223122cc0040c182220d940c38341088a074c0ec80c10442093408b4221845608bc5a2418588aa33e4aa340c186ca04440c38b85018247941a08bb7088903061b28111030e0d0422281d903a62e14060871516fd03065c28235030a2bcc5c28af101822e1455183650222061c1a0844503be2e145758b8502220d940c38341088e11140d781d30a522a4c3e88b4f124e237c2cc855906ca04440c38341088e2e1457a87fd15dd061611a83650222061c1a080c1088e1f440c285290e0e0e6c3aa85fb126a24bc490888b047608840888365030e0d0422281d3153508ee1f6837a8443529c196837a830b0d940888187068211140ef8b1306ca04440c38341088a074c54e80c1046a0c141f68aad170a04441b28187068211140e981d92b7e2e140888365030e0d0422281d303b2077cad98549035e111c110832b0df61c7c29287d1025e04cc00a801b091a024403e8b1b1652183cad887250e6e0d7448e8881030a2a7c7184235ab662c1c1b28111030e0d0422281df2b662c0406083650222061c1a084470fa211140ec81d3170a56cc29382351752301c1f6839b0eaa0dec44695bf126e0cac37d85fa846b030429383650222061c1a084470fa211140e98b852b661bf411d835d0dbe183c30482352b5217ea11ad5b306ca27f46018c050e3e08d419548dd8ab20fccacb46df8fa2149c37e95af123e240c57485fb8736) (q (ReplayFast.packedGroup 6 0xaa46a2863b000a0004138912d2a1d171e2e386d50b9532ae71d822d2bcd32a67f093291dc9310e621915a993705045d24c998f260c9414e9514992708b45824c91853a19fa392c79d2af62e843924c8f894e55e2646cc2118461f846074c898b42563a634d3510d8631a263dcb110fc22bda63bc69f103131d6a2f94de98e310ec91b4c699e52501254ec4c915393196b1584b698bf17745bf4c5d920a492a006c8370c6e2224006915288cf1ccc398846698b318ec9304c518f261b0c33f4c4b866e0ccc0d646638cc619d424b4c478f3a1c92621c50b2bfd31061b08369043530ee14e8d6498731dfc3c59284986f1e1c3cc928498571c6c1954c078eba4a7a2f0c341066609aa2b9c57329b908a6114868d0bc130161fc81ac9807089416c824491370f9c44d46978f5a492c34b84870bba157c271975497af165c2c88f88974b40e4c058dd5174a399c5e8c03726060a4438fc2591242451c03682150e3e48a25d2cba5203d2ede35f826723c20952539c637094e0a1415b892d000a000453993c4974b40e4c058dd5272e2e9481f8edb08de40aca20904317a22edc8204bd1a072602c6ea9397174a40fc76d846f205651046949042906b0a2c9d488f7120220dc41a91530002537a5dbd80b1baa2e9481f82670d8a2edc9ca95a316c52edea358e67203e2edc13c93a2976f1b1413382fe975b1614a84453b8c8614ea5d2cba508ea40aa5d4c47b203d2e9e09d9250974b602cb588dd497470bf48224b8f890240fa3dcc5130f7215f25bdc0a116f52e36276846c96f701040bb832509a603625bbcb8d16ee2dec3ec8b70971b2e3c5d187dd17192e3e3ed87e5171d2e8624a9367273917ce02e85f308d52e1628e947896ff5ae4a774b59a93a0452342c5bb042a03e41898684969f18ec1418ba6968b09f464694ee96371e1c37c4b19a2f211b258ac6430b4a16ac29dc6b9253514d629d853491871fb4a1647598e021d64461873a96170db43a3481186da20446694b0787f62f52582c4032d7d2bd638483a1062d212638995e286a70d4c424942e95e70f4c8e24aed8fe60f2c2234ae98e2a5612572c6ff0e7903d607a949495af0f2c4028446958f52740604abf8e26467a117c22f22252aeebbf91e70d052abe25295f495470a840bc879d27c9095612a8051009e5c6a12ac06700d209548974a9f8e1a341254ec5bb1041236e29b84d68e1b1c3454d485389c6236a3abc25b042d1c3669c870d0eae3392386c70d19c9156e429855a953724fc69c485399ca60143868d4f10a63394680823d18fd2a1663f8ca71a351bd6280858526191b9e8988cd68ab7022469c452f808a2a12187c1d7012106e654d830f0a5e33bc37a8ced037209e4142828318e23f5c01f855b0c465dba297ca9b153e0c3e0dc830f0c9e463c49f827d18fd0c3e0dc830f00e214ba187ca9d0dce06e413c830f06162abc3118aa304392abe0dc8279061e0c2c10a8aa3807e09fc64746e7953606e413c833d066209ac3734a9d8dea06e413c803b2ede098454e827f1ad52a7637a864f127e352a37ac1b90dea09f454e8a9b153f193c5574a9d8dea2a6c0dc8a9d050a33ba54ec6f500e206e4297c28b0a5d1bd62ff8bd11a9e2a6c0dc8279067a0cc413f828318e23f5c373826b2ac2022467046e78dea1b9c18585db042d2a6e0dc82792d262a6c3628c3b1a9e2a746288c37188e08f40444a9d953a11f45514a9b95362a7c55d94811a952a7e54f8abb9a9e06e413c96930e1a0a1461b4a9f89022a7a551c28518ed2a7e6a781b90e1a2a761428c7e953706e413c96931533193c547c93f157d260649f8d1a925f16740cd928c837334e40dc870d0372214e682893f0eaf022411e8c828c3b089c6b3455b807e0a6cb3a44a9856212ccaa641b9837234e2224c6710fa628620dcc449047e06e449f864f0d9a187413084a9198e193c04d892e895312a423e8cdb1a2e326425282b1008a5532254cc65188230e415889812dcd11260dc8ce510a634e449f864f0d9e1f4454784490952026c68b44a9927e32ac25384a9192200c46a244a9994e32ba224c08908924d5c65786f7297d112649f864f06022a644808835089232642378c9b194e4fcc2544449894a18dc47b88d30e4e24044398837056224cc8a9808d05c2557c1f592910ab611243ab94ec953324fc9d485bb152700ecb6d4981a7da24fa46fc5ad11de23942e448539a72214c564808890a732e442981530111214e0208c92895331a404d8c76837306e48c784a90e1a06e2378d145243e543a254c331067a12a4378826b037200fcb6844a991be06e455d89810952237c0dc885319c112a66a780891f6a214ca8d8ce919b218ec3bc84a89303329c4298cde91bf06e465386f113020214549864f127e346c46f8aa3009650e2549cca7006e310c0c582a9010a0b4c19e833b058e2a744aa954d008649524c0c1b90de226045494a978fb625aa549cc9f231e2a624c0c0890f5e2a6a0dcca9719462b5c0dc8c8305522a4c4c08d1b009612b4990954d10722a8c41688671a9e5f04a6f4981930206e2549c2a9127e129c31d8d45000a00041388a73a25a526a0dcc6f103722b5c54b86f114e624fc5498d4b11be45c2539cad7152e1bc45398d4b11be45c46284a738de22a5c56b8a9f18ba29cc6544a9f8de22a5c56b84811872) (ReplayFast.packedGroup 6 0x4cc652d81b90ce230dc4ec929f85ae337230cc9cb22823d8c79d801f0c321894729809724ce4a7c52e87e50fb62904a518a60a53f3cec97b87e10fae528c52f52679e76286450b87d30fbe286ca518a0e8c4b124c24586270c4a19f2729ce53056e0aac7644fd586e2452a1c5c9cb22820e2c2ea8f3b0926122c933830d0926122c22c8025003223843b083451d2e471410e867112d10e2e8a089cb1e764a7c1c589689eef3ddc7ea84171f053dde20884131eed0e2e13084550ce2256c4a8895907162d3294fc5d50926122c933c67d0c4e499a888c7e112d5272e8a08f6308aa25341b489cb0456444422383f504c2080c5a6896d12b20e544ab5111a28225344e5829d04551866249848b0d6e1abc30c867c8457124c24586830c4608aa4e5c94d06d245047b180250032272c22383cb079e4444334821ca223124c88849cf8926122c31386250d01272e7b1801f07ee0fec1fc83f5012e25a422c84550d6e19c48fd929f139e27644e5868d1ca5340649f8d00a6231f7c50752f78fc21f8c51f51d7803e024a8a0c5df20d51b662028faa8bbf17fc2ef89692282475c33886690db21164012801908aa294490282188db325a48eb86690ce206e42ef85ff1ec6124c2458459004a006497b860f0db21cbc3ad8e97186e471410e53098d3e17d236cc6690ce206e479d93110fb64c2499886d92a8a1b4236cc02500321b6410e533188b2115439885f9186e462e19a918aa623116422a8a55240a2722984c45908aa284c90289b6a5ef19a40dc8f3b08b2115452287310bea17e434f8c37066a0d0452684470fb628428ebd14125ee475c30886131491475e4b484550bfe11647b185df22824bdc8eb85f50d4219b498489e513aa0b547ed84751fb94c2630992f7a28225a42ef85ff1e76259422c84550bea116422a92050d3e27144e387d3139145062ff845908aa45042fc83350e9946b64e387d7139145062ef89648c1315ac27a45df8c124bdc8a093090bfe18242ef92f7228246b45238a152662341498853318926122c10386828bbf124ca4585dea62319dc4e98717186e4a14173876113c609b450151ada35a295a8a0c5ff22820db450a52f78c1217fc249848b301e182497b93098c02295a97bca5708123cec22b87350fb644cc5238a5b0e5e1d6c682950aa5871cbc3ad928495eb0d4457a521785ce461caa24609a42e18244b1860112d51dee249877b06d21c8435a4609ab4e1822510c6031441182690b85ff004a006496186050c122924963c91104354b0e30189bea42f19b490b91d120294a467ed827d1cd9485e2ec9217165a19a433685dd08b2115c94895452366254494fc955253709b44ac52919e761a8c4b7896d251b1f4c4b5526792da25ac3f0895aa42f17fc7b186d0a3c335844ed516fa2de271a80ad0151299475e3098a50a3a3009400c94548bbf115422c85f519fe344c68c85df149d472e5968214a35b18244e1519ba1060adc77451418926122c8fc87470e2219f27b7d14114a526be4ea89cf0c1226ba7b1cf631ede06128b7c9b70fc227128a0ca510fc2284a89dc45504b20e6a899ca5914ae1f8450a512d9bc6115482d84772099448652d87db14ad446652d87d714b144462459308a21b060c9b4501984fa4062858c4ad0b95409627a895ea0334cc489a50158c1225aa7e3c49128de16027c4c04b269d3dfe38d821a9317122c00c807e875b1244011898b075a4f0c50c4f7d8e620d141a4872f24cd3dce245801900fe0f3403e4f6f8032007c8a04f638926122c9644f3d847e03e40324f3ba19a115492190709e5f009400c801f0046478a794c7170bb5083e0fe820f004d1a3eb5a868e9e4b22dc41b8f23856e524a76ec50f30353ae60ab8eb18326512a756c5912f113aa671f936a81ab0354b9780d09cd717547504e698f864f6a71fc311014e542a6b7c18d2d4d33466b78cd10282051409e8e3e9cc3201458544f989f2416272fc03b0baa397691a968f20b1394e7f482a91dd938de08d9323043516c622c85b09c6b12c428092ee89530a2c25482b1000245ba718d8132479377e33888010f49324e1b78c928fdb1d6c38787ed0f41240e2a093068ef70da417992168db30f2c404836105d65c3a2e2c6530e0a183cad88925123e23a448185c50db21dea6b7cf2519a238d40a58e529ad70a147b14d6193ce1f844f24d4bad3e00840864d4584ba00ec03691471a670d9410a4cd19a663cec6688e689a673c947244d1b809e5b72688c515258d210e1428843116133f68048f13272e384267cc36b07ee2c141a680eb0b0133de06f83e9110133c63848317284a5dea677c761252e47122dac5410b6933b601c92f690970da41768446908f0764853473b86d20bb422243c786c20f1c22244ab965a19fa122c3570b5a089c385831710ea21ec47688e910c224542f185c5048a300c31b84ab05b642c4b4286568daf089c305824689cf14242a5410186be1f640708101108e212c8d4892909ce1b5c39d4ceba6e211b2674c71316153396395832f118a13aa4b9d385012d02b605880ad12e533861918ee299bf1c2c6b34cd986c20f1c22341038206030211cc73104720d3266bc6ad04721ac2668c13f028a38da667c3e7044a0d5c9be4ccb8c861adc3564cb9a5c20ac425993aa995f1b0cbec46d5881e0504aba45cb8516)))) (q (q (ReplayFast.packedGroup 6 0x13acab6861885d70bc417582f312a225541af9623076e4a6a1e6c48b00323dcc03f82f108950d3e1a780dd079a0db430d84e505e217e47b9902f2e1e551436745f989ca03741e682f1054600941a786210032189c8d744e5869e0f3431391d0879b03741e6898b09ca10dc275c31b12a113961e6898b0bf10f3617880dd07920f343d28019250e0a8a1a9c0df06a50f361e482f103720d3c06e8f3b004a006436783cd09ca1cbc1fd918719b20a8c943821b0bae4a143e08b5f11f229021e6d06d0032007c22a8a8300ce25b43b98b4c8793008c1e684910c310d3e06e896920da13ac7b9834f079a1ed41e683c905e6588a1a7c0dd12d213ac01280190db20bc4179834f04311b6606e906d09d63dcc36c87b5917e254236cc491004618661dc81348adf15bc8de44eb92d213ac245801905e201fc2fcc0dd06be25422e1c45908aa4c22275c0dd12d241b436585c30d465c3c1b6861909d6408c7f2828905462542275c0dd12d21b2c2e186a32e1e0db430c84eb08b211548c585f905460d7c4d7461988963cec245801900fa4a1c90987a509c9170e22c8455231617e44b480dd0d9613ac24986b5205e170c2efd01512c9170e06e89690032124c365845908aa462c2fc86b507f6111c8368f3b004a408c3b9896d0eb6473c62044eb88b21154902921705e61b2a1afd531050a2db21a7c459004a00642ed832704290c6e45f906c8313034426e40dd81ba4502071c0690735037606e81890d6e3d8c18d40dd81c60d3c0c486b701ba3d8c1af91d707ee1ed4390435f9e760d7c18784e589ca13ac52187d3148113ae3ec87df14c1139652e8a5f0faa28fa187c01f061d0d7e00f94091165038e0c480e3047e19c41af434f81ba0db4071823f00320094bbb431b8596394c4aa41898926122c0c485d50cf90626071823f06be0374ad18f6301ba0f3c8c580e3047e19dca0785df0c9e124c245845908aa18ac0c485fd27b60fdcb878cd906620d3c1b58e9713ea291c22b870b0b8e23ac4728825123e0c6c05484e5144a1c6426f44e5815e1cf44bf418981c608fc06e8f6307f633640c4435f804a0064af2424588b21154350911681bb03744ad422b844e476206ecf631fbe08ac79d80dd04890b3e1678a610fba2902167c7e30fae290a122c96d0fae25ba06ec9690f560b3c0718f3b082208ac2ef835f0c36188406e87e314a6292c122933913f10376115896d059e038c115835f0c42186c79d840b05b20d5c2ef864f08ae115427589df147628e43e48729044e1c142d6874f0ece170c4ff88e3060a23b4440882729ee0374272929d145913ae16780e30d6e0b647b194a3003e0244165895486bf3cec888896c859f3cec07182d9045610247b182cf06be478489986a30da10e2e97b8a5d0fca29021afc91122f6255c48895cf0bbe006401180d71e9225740578946859f177c79d84112046038c16d822b0032008c16789bb12220d7c3eb89fb2b9e45ec06b8a2b23fe26121afc29d13ad0b3e3ed861913b108ae1158d071a0a30da115d01f1ec63cec2088fde8313009400c85d50435038e11580e30e1e1cb41af84930916116400c84570046452c99c920906620dc44b88c371d2e26cc4ed84d7136a26e406b8389015e3cda071c35f04560e2c2ef8f3b08ae0624a1a8405285a154452b835b0fca28f4893856b134e28c407191e9089228920c4cf3b0c9e177c8a0835f09d61b6422c838b08aa1adc88b88db14a20b3c5248189109e22542e342cf88aa1ccc67f84611465062679d864f0bbe45041af84eb0db208ac22c838b08aa1adc88b88db14be1f7451f89c507d608b452881b91ec6124424584570cbe30dc2d585a3136206bc2a8846114664a742b680dd068626a416780850311236e1ad87db149a295437f85ad296a170a36cc49309161a0430c8a5689d70d7c1158f3b0cd2448411591410c9e115c397875b1a0248021afc22b139645042ef89b709d6273c50b864f08b2115c22a8a150cd247ec5088a130dfe16b42e188e5123e0d7c4ba94b9141a1896230904a86bf0d7c57244eb939608ac3388a1488931c6446d422b8716272c8a085df0c9e3cec22c8455133a08ac31291330d6e188c8fd8f6f0db2285c2248a111432499cacd87050b5a1f7c4cf85510b86283c471856b2352283423080e309d51b6679d9141133a189411586d90c3226ee52f87d714b91b667b1838b133a450479d89cb0c4a44cc35b86d8936311547ed8411203926761c589cb2282177c3278f3b08b211544db89c722de46b43f1911d138626f44e086b70c42528cacd89bf133a15442b587050b5a26ec2e1846101c6238c8d484ea8717272c8a08f631e76007c1c589b7136227244e391ad0fc6270c4de86b7294627924e4c38b13863cec7b1914113960e2c4e48025003219c4a2a49c9936226dc00f916f138a1f943ed89bd1392270c89386b713cb025c72949db8e5a124c24584590ec23a5cbcd4449942e286c2248a148c331f843ed8a610ce2296a1c5c9cb22823cec1c5861913b6279431291e093cb3cec4f289e90e5e30dc0dc89e293cb1f6c4f1862713c918661c589cb22823d8c79d84930c324cc494f872d0c4e30dc3588cdb0556345a94fc45908aa4a7c50a8a1b03721adc8fd8c3714261a3468c53318c9e1cbc6808c36a53f4cc43ed8a57037219c461b929f13a9) (q (ReplayFast.packedGroup 6 0x13445a483db23661c4c505852902d90f0604180af02720374248848b0e1e1d6c961879f066249aa1d6c083015e04e406e84910916006401182ef075a21242a680d9078202bc09c801905de008c04183ad1092036424584910a9a27e451480b11e8a149436d8a40875b0eb4057813901060bbc00c802301a2134406e83c1878241b2268c4910916115c2a6871309b90f0679d8771015e0e9c177813905d603746a885c907c217ec7c98295082e46c21d6c0af02720bbc00c802301a20bac4c189f9037a02ac1cf8f371e4e170c1ed430394b21f8c51e42efa672020e01180af0272124409a80af02720bac06e8f3b0032008c04183c5075a1b643b08303294a03642688a2713ee295c058839f05de0f0479b43ad9e760bac04183c5015e04e406e80190046285c50a8a1b0fa628643b08303294a27b406c8703075a1e948fb8387104d0f164ba8d3481070bac79d845908ae46cc8de870b01060e2c50b93111431020e057813901ba1244245801900460c0c38c80d90a8e1e941e280832bde17ea385c0af02721b6e2488023026a15bc09846d993761f843ed8a608c3b28f4275c72f0eb606e494243d388ae135a1d6cf3b05d602bc272813907a6286c3ec8a0f0a6e282c05883c1075a3cda272c1b914290f4e3ad872f027212442458023250a1c641e9854689a33cec22b87db09d602bc09c80dd0916006426887a509ca0f342e4807d0bf5172605781390922008c09a85c3abde46f2272c0dd1e961e9405781390922122c00c8023026a0df41e280830bf638e4af78285285a2762268c0af02723cec248848b0a8e13942688f3708260e7c1c68f2713f627ac2ce91bc89a304e4248802309a11396248848b0272151c01183c109a30f341e9d12702610f3651580b113f50f0622c845719661392181c71b0ec20f043d042ef81ba1e94057802500321e7c8fb871b05de0f1410e42ef82721244011813482db02c47a240af85d6037479d849108b2009400c8457129205b430480af07a60bbc181853f0a8225d4397875b09a228fc4c281b90f124a148e783cd043a096c38544d19e760bac4a4816d0c1202bc1e982ef060614fc4ba875b0e5e15042ff851b08b2115c1ad87e5147a287c0dc87010f12473c45f86db0e790c0e2ff8025003244cc1c5853909a245bc10d86151ede089c4b587e1145227e438094c708220c0a268d1330bfe116422a862323f63dbc26888eb11ca209448f85c313ee2bd452e45c38fc250f44fc44d189a21f845148a4b0b5a1c042e444d19492297438286d885df0f4c057860902da252417580dd1e76116417785db0dc21c5c89984d113ee29744dd835115ea170c3e4887b1ede3584430861d22de081c4ea826d140a0594606461d8c16300a268c0dd1e760bbc22c85db0e2e2252177c3d3015e18240b6894905d6037479d80250032086c10e861d09a21f9422c8455240a14fc1ea88bf147a28ec177860112fe408a30ec3d3004a006410e821b015e18240b6894901ba3cec248861d0a7e15041ea8a3f130a0bbc385cf77287e0a8a30ec01907a6009410d80af043a0bac06e8f3b09a344cc17786d287a718241e980af81ba009400c84d1015e5b141acc4590e2218842ed40af86b218240b6894901ba3cec057853f0fda23a2057c4d10c12037422c80250032115499c821b015e1c448df85db2bc6293c4fa897d138617fc113835107421c240308d6689a34ce479d95a70c1208fc4b89119165a05b428d8949015e1f8c26843598c123cec46d83590e16569c88c43598c12252446d9339015e0e1c06e8459004a006422a94c50e2246fc2ed95e30bfe0f444be89f51386293c03083590e121872385c949109e2cb43048f3b1292236c99c80af0fc605b428d84d193ea28f4523870b15ea14e4174887d144a28c446084b909a1262e0128019239608721e9c16d1292037479d896b0fc225b479d853f07a61c6c8ed8974930b1f9452b497f88223f924bac97514861f6c51f49758fca1f7452f49719faa270a474ca5b0fba28f246dc72d02da116422b87890662452a45fca390fca292244ac6090fc225b2427c3d12309209e5088459004a006422a89ed043656948fd887b142623a430086d98b5a17220b6c16d0c130bac4ad43d1804a00643108627298905b64b489491e76037436c8b4902da0f443da828f2362105ca1b8169053618240128019003e41b43b88e731e8a32a492880930b76086c1b88627243208b49a9826a8f6b444479d460988aa414c3b8904c85d3115c22a860882db3cec06e8019003e05b4836877100d244b20b6cf3b01ba2d24012801905d22cb410e891123e2096c4e98a4723620c6c329841702da3e62174cf3b0fc21db417580dd226627544dd906d05d2194c6b08a4905ae188c89d91b08db325244b680dd0f4a0f5436c949112a11b6606e87a507aa262a174c4050d460ba2312c37108ae11543a694b90c3e28d43128a528c331c4c26b40af81ba116405787110bb6188452c40af804a0064011933913f2086c1b88cd3145218644c180d7015d18668bd862714b102be0578f428bf33cec248848b0032115c011899b0a9a1f844cc884926721c4c0c444eb8e321372272ccb10f110bae175896887ef009400c836d2eed0f3601280190e2e3dfa1a7c3cb22c90bc61fb976a85d70d3c1e6834f01ba0bac22584910046) (ReplayFast.packedGroup 6 0x188c0558369029e204c3fe896f0fa21d4422c845523f606e40128019003e008c4b2896b12c625648f183ef0d0e2474476893b04521ecc1f289550aaa252ca33895e8ae3007c0498d211f561af404d80828157189c2ff80ab0406256c4b689571ad225aa055c6230c4e17fc22c845523f602ac3e8896d12ca25ac4b1895b12a21bf41ad86530b5a5b5c39c40e381c615c413385248ae3061412c80e28a731b2489d40e38032007c22a896d015e25a436480e28a4b1154a4f852484571cd44a682d308b2115436085f5030a25942ef805f045514a60738c048a4b46d46f04303acb20c0a19fc49524610bb619f82ec89d31014c0b44dba72e32aa268c171191112e61fd8aec86cf0d9c56b445b8e5e136a20cd3971ba90fde1d28bec87cb1f5446e43d18b9e4cea1e6c37323450f26380870685870b0c8d043c180ba55621d6cba51fad0e2e3878e6086b313042b942cd87f60b32057c76d015d0d5e1858d08865f5a54bfc43038d8a545a177c03124a50bb619b974c85d7123c9da42e98b36349a167c4a52f75068e0d781a2849312bc31e4245af6e3132112c4952ce106f60a2967e83136014945414f92da02be4b480ab015e1244011814f06d20bcc22683f907ea04da0a7c0830032007c22a80692369038617780dd92c6116c4ae40af815602bc0ee814e815f0384057849108ae11540c4834306760fec1fc83f501ba109c5218a09135a15f438a84fd13f628dc1ca96c8831303840c481bd01c20db41e48446837b03840de82ed07ed06f60708189a672262a0b6c47d1be102ae055895a81c302ac4ad8f3b12d61f7c0128019003e008c8f18f3b0fbe038409c814f8922008c0eb813081c33cbc0ee894881bf0fd41b083b7088d02be057896d251a3cea06ec49309220d141fa8754815f3cec06e814f01be03840418d6d015d053e52c87d514790376070836d004a006406e40e18f5602ac0418f3b0782037c50a8a0b05de116c50840ab81063cec20480ab0f561f5c1e086d92232037c1778a2908b6292a055c0ab12d9037e00c8457004621243898cd305d60d9c0c440ad8c0a089c1c48cde81573cec22c84550fc602ac3da80df015a26441678303223a1f241778a3b0dc21d9c51c921913fe26f41c5838f06ae089c302816d109225e40308cdf13e20d9c06783d1065502b606f80ab0f6a020c268814f037a091412482e9080a1a8c3e494a30f9a1b843b385512bc6486405683e9044a26e45118977143a03844fe422588b626fc522897b145e2804070c357044e0384230830519c906f60a780af0105053e79d845908ae11545968711237e578c1779119144a270c4be8a4f05d246cc1ab8729044e28c450184b901c20c141f2832f118a118427440df81561ed479d808301be0894268814f037a44641778248837b020c249845505d215bca5181bd0dc2578c1ac91bf05de1aba1acc0af0d3e0eb422d89e1137e29144bd8a2f14020b64394860b06b10eb64ee89b9144625dc5108a1d13fa0b64394835980c203841e6414f81062cb412481bd0dc2053c90a4249949a116c51542259e761f8c22a82cf0606277c2b88a2d2b4e3cec18189bd07160d5c11282d90bfe186c3108a3b147205b4230884929ea25e447a88630491037e3da8f3b0fc60d6418189df1346569c4de80df07170e2c51c82ef85de0eb206fc2d91e760c0c167845908ae17fc30d8a3b0e5205b4424871312f246cc06f806113fe0f361828cce871716ec0128019258d0d6605587b50716569c05587b509a20e2c1ac8279075a0e9404183cd0bfe186c20c89e1137e0d5c678933913e51066382865308b61062268c4570e260bac2fc84d6883327744dc8a2305ae0d5c11285ad10b90f363da80830032007c22a917b00d609421d6cb2d23a10e2e3da8f3b08b2115c4cb911913c6269c17582e907ce2894518872b0716291c59687111386578c8d98357044a0b644be8a03036e0c141c78cf7112d0e2e22d808286b302ac3da8083004a006422b801f00460d642fc898905de264c22d861913190d663da82eb010625444ae845b12c60bbe336835885d7115c29c8618815b269422d89a081573cec09c80ab015a04e400c802305d6212499c80d885d704e400c802329cd06f620395cc815702ac09c8f3b015b02b41c5416d81063cec1818a1f0c42116c51c414f81062cb431380af948e116c51240ab815604e426884d9015e330429486db145502be09c84d11ed102ae05593390f6902ae09c8f3b0922122c055854b09a202b636d86d881573cec0128019015a136405780ab06e60376ad39776815b1f844fb80b109b2289a055c0ad13de02ac4bb40af944a02c44fa40839e7603740578139010605b417782eb075a1344836814f14c21dc47a284d90799053e06e80831e7605b41d6860922320d6483680af02720bac1778491004611543eb83eb13f2292c1a8839f0a4a260c0de80ab1e4e3cfcadb887d10ee213444c84190262063c0a790b11d65149604183ad004a00641b986252eed0f061678a1b14321f5450743ad875a020c387872d015e04e4248848b004649ac19886a925090eb6041870f015e04e406e849309161e94956879e85d70bbc04180af0272006401182ea82db0bbc04180af02720064011816d05d7036442480d082db0bac1e083ad13da286404180af0272037479d845908ae))) (q (ReplayFast.packedGroup 6 0x25a43388ddf061e25ac3e887ef037e255c07194cd0ec2047c48e85b5129615f48d4895d2b6a40920dfc18512d202ac245801900fa01fc18787ef12de03cc4ad83d51bbe25ac3e88671004a008c00f91e30e364a0417987a7128e25743a783cf2b5906160558185037e1c3c1e28f3b100225a20dfc0250046006400f91e301e6256c16980ab08b225ac3f28f3b037e255c185871b2586207436386c90bb6258c29c86ff045506fe079895b12d60d6c3f294cd1252470488f841b1296256408f8949037e0e7c20f418592d20b3479d8185054602ac22c845510021fbc1e483d323f6118407980ab0922115c071811f03d215f42748c3112d625bc4a5895d07d6257a071c0250032007c01191e312d625bc4ac80e312ae148ca66446181e602ac94081e90416047c0128019003e008c8f1896b12de2564071896312ca1bfc300893887a702ac1518019003e0f4c94080650a490f4e1e9962287d70d6c3ac43d381560a8c1ea91d285e7033c17943cf87d6247449d80e30f650b3607983cf12b60b344b043cf81561c3c1e2430f87aa477a0c2c185061e0f161b38960861f3cec18780ab12d220044b5430f830a0a8c055830f1e760f3c66483c502721db422c84570f261e0c65f8cc518de335413e80332aed0f160c2830f1e760f3c66480ab078a25440c2830f1e760f3c66480f30e6a02ac96191d310390f161e28cbf1c8e3f5c61c828d1f010f1613e8c6f1c9230e41448fc0861f1cd407980ab078a0c3c96187e509c90f3e05582a301e6053c274928112c2256c3e8835b037625744ab94a71296247c08f887712b20e24ad2418581561c3c0c2896b12c23cec07987e512b50616151818501561c6c4ab418581561e3c0bd870f12d602a43e886fb03090f26079895a861f03cc055861d07890a8e151830f077b06e44b4430f804a008c00c801f23c60c3c1b38f3b0156124422c84570f064b0c93b896f01c6355a1b3c0f312b602ac3ee896906bb13ac4b7430f81e6256c055878f0e1e3cec166c7e512d50a8e055849100464f0a080c0250046006400f91e30156124422c845725861be44b7927701c640f2079c30f059a02ac0128019003e008c4ae83c9035e0ef415195b323ca0d8425c8947015225bc1ae8367088e25ac40591e301c60404079895e86bb02ac15191e5079e124441d42a3877a02ac166895d0e320f3c4a4830f0916006403e849308b2009400f802312ae0f4c29b91e306ba11841a2833b07ea3a5c4ac82a3072630b44a8435d804a008c00c801f01560b344ae871907920f4c29b91e30a36255c0d787d10fe625bc071880f06b911861de80ab059a257438c830f1e76111c198836d258625ac3ec896e879302ac166895d0e320f3c18783c9077b0f3c011849101560ef409a43c988b2115c27a83c90df20cc423043c986720d14222430f81560c3c1e444f58922008c35443c985a602ac041870d09ea1c64961896f09fa02ac79d87d9079113f627e8960889302ac22b844889fb02ac22b844909e913a606484e889eb0b344ae44e98e320bca26fc4731c010f3e05582cd08ae257438c854109ad0d760558f3b299a20144b542f388ae150426f42cd85e602ac1ae82cd079e25a21f2c70f12d50f3e34480ab0eb61cbc11f845908ae06e434f86f912ca1c5c387871b202a258c4b58957122a23cca1e435d92de0d744b443c9ab4625aa1aec4c907ca13a44b0808305e602ac22c80e112d60d741e787170cd2176c2ff861512ca0f24113891d124a23b4430824708e601842f289470d1a0dac0ef872112a90f3e26483e5079d0386070808289d3020c79d87d912d603844b443e581560c3e404896881c7038c1f242f389922534187896901560bcc40484e9079f0374041430f929a02ac22c845512d206e48fd880912121dec79d896b061e0f3c961430f92de55143ec91fd061e2582274c6230cd21b2a1e7c0ab0e361c5c0128019230e0f3c10e446186761112055c0ab0032007c034852487cf11cc1f343ef8a3a2222071c5510aaa038c4af43e788de37221f2c55912950916396872f102d08a615582b71d9902ae4b480ab12d9070619b834704d503ce248845708aa13d494e80f30af906161aa94b32999038e22b845501e613f2057c3fd176902ae05780ab08b211548fd81b90f56124c00c801f08aa25940c2806701c6070464986b512aa1a34122908320aa11d483141c192ca1eac22b845512963f1c618895f08c21574827908f08f642ba071c4550e661cb44af896b08c2181c69540af815e08a40e080af0156116422a91fb01c60f944b787f50ff647d44ad80af0fa2009400c801f004611544b2896b23c625541ad86fd0c0e06ec0df83e7240e1ce44a58949081e2474445811f2b3a25620a7c0250032007c011814e87cb07044b791f5015e1fd4055845908aa47ec071896512d6256c4aa8607240e226c16b83a112a2080c4ab41c181c6007c049822d09d225ba0a7c95b23c607044a340ab815625b40a780af04531ff44b7414f815625b405786bd0fa2053c1fa86230bfe116422a91fb01c61d441f28c2712ca258c4aa82290d1a23c4a2443e592da02bc36180e30ae1053e05583690c46189c2ff845908aa47ec0dc814f0fa2204c3fe896f07ca294c52e8a4b140e2904343891d11da24ec114958b2b06279c2aa89ab28ce28d21f2c5ff0c4e) (q (ReplayFast.packedGroup 6 0x5dd239ec5ab08960b2457b4739880e4f6a28fc2c916e1015e02b851f0e4311bc738451f807e147c14897e926061b6c38f451f8d460f5439e851f0b2614ac37dc46f1fbd147e04486fb0a3e4e5c39a917f091e0964148803f0d7e1ce417f948b226e007402782370429147e1cd87210a3d1bee1ea86a30e7a022423797e90df6344c3318ee88df7164c250845304c23a0c76484b711724f4445c921d0b264844b7d827f0ee2148437d8eef1dae1af414d816116b91bee45e88591176491c37d473d8e7a463c23790808e7b53ac056473984c20a446294721852201fa02bc0570e411cd62378ee88e430f542a886a30b261bf461f94f08dfb11bc83746a388de419a2a8c46f1dc5147e23784771b1d083e362959f0b5e07d4bf840ad88de41b202bc3d5041e015c0568ea50a3e14042c986a329e1147e2378e74841f015c74e80ad87aa147c2a8864f0b2612842298477041e18dcbe294f10e4222e42a7859329e222e44338fe30dfa04fc15580ac841f083c83f96451c3d1bf62c98fe31e8e484481e829b0e711a8e9a088b88aa3463c390906c8a3f1cf48c7851e896b12d445d451f8d4641da056d4f11176242c31b8693248e22e44338841243a09fca7180110d525beca2182e105be557c002800f0a3e02b405d40578dfa154475283d50346015a37ec3d50aa23a742c9808908ee11bc73d8e791cee31e46bc97c51cd600ec1308e5529e222ec92396f1034a398c75b829d167608642d7853d064e07d4b5990e28aa30f5439a84770e9e5f1432785510942026c3aa92110dfa37123aac4a10c9e026caa488b910ce41bc3aa93b1034a05849f18dc48eab4ec46e8474f8e6a1cf6be2864f0136419a39cd4e30d5216ec0f68d648e6b11bcbdf46a3810a1a8c04d4731a72e396a395c64326551ca62cb91088e435f1404d47178b1a43ea164c66d201a104c7eb4233806e4f3c8c4804d1c760b247d583350466182403247158fae2c9a388c6df0e751c2e3b8957f2a911c06380848d232913ae27595488e0f0f54381c5930a551c060ad809f27862a3237ed39727623f8a37dc037009a38ec94982a502fa0b7c79e81c4841f114c2508593041e12da36dc29502c2149a36cc1a51bc90c1604f883b0ae109d618282748d9725141588c488d530aac9e446418c8222ba351d7c51e350f0e1e182f68d1b00547db4687a51e13a40bd466d881e36da331c0372add0f561ea8fa08ca75494170463d851e5d92313c5912c4d1896398872d0c5d083e28097008033006410746238032346a310c0190cc5187600c8c06845f00641174535803214d230dc01925f9186600c8ac681eb006407a460980322d62303c01927b1181600c915a8c030064a0c45f980324d922fac0191a190d5e00c83568bcf006454845df803257fa2edc019270d172600c96788b870064aa145b580324d0a2d6c01924a915d600c875c8ae70064a15457180324e322aec01927ad156600c91568aab006474445478032453a2a0c01926b5138600c84e08a73006489144978032125a296c0192225009e00c80268a4b1f0c3b545238f76169227ec8b72a0513d62ba830c89d74a9c5a744e98a2a5e9494744e5acae3f2a26fc29d29b5124e14985d5272a14f4248d4232785122e12c939705261b142ea930f05f216bc8a1446181924fba22cc4cd0a59115e13d88b9116e219c41b914d08ab002c8a9444980fe0e6a129c7312e6d01fe95080130d7e094c03f848f2915107e14a8bc8879f190c36294292916179c1e7441ba73625ca1e2c29318d64e54362825b078a0b04bf343eb82c24c0a1f3c49d22fd0f9628492fe87ab11bc7c843d38ee2164493e84b6879f0064321849918864cca1e4c77f265d0f1635b864318d60b04149825b0d620bdc3ad97810fe647120dbc63f05565c6492541b3b01637520d8c1b1037606dc0d98b32877f1c744e643bd82ea507428780f0872f5424241947487273f8c04d8ed281e3006404f803d271e04c441d81ad1896039c0789359077e034205ec7d70fb62ca205bc3e71fd611f46e34003817a000c05b43678932220c3ce865a86bb3e9c167435bab7e4b7428c8b4086a32bbc544839315c50ce68c59604861f2a9c88d947c861b00645ea96ed0f950bce5c2947a859b31dc40f42a38876207a116c141051a01da115c59320cd06fe7298506830b050c886414faba222da080c22d0d5d03ce19c8345088d0386070846f08fa37ca070c4df211d020e81c847b0105037668e8d4c81570a1c7404083a06240e203ec07d08e611bc702407d9bee11f4849402588de3fb200fcfbf0b1a431a00cc01f12d200640708019003e0094041401988920062012c0dd0792007c79d8a9712d202ac38b835c80471c6c37c401f815600644038968803303cc4ad80250032007c01191e300fa02ac1b387e507c901f603e80ab030a15044ae845908ae3cec3c68781029e255c1a8810107122564186811f23661be44a5896f0e661cb44af875912d50406055807d0f021e343ca8100830b01f40558491091625242a38719078a3cec3ca8781029e255c1cf8101877a04020a7c0ab00fa1e043c6879501e6116422b830b0df20ce46158185029e06fc2a081eb199906fe1cb816b19990616248848b250247aa071c75b0e1e4c7a03ec0ab0032122c0c2807f00fa0f54248802508ae007c011845523c6) (ReplayFast.packedGroup 6 0x2b423784a10f1e00c491e813b1c624da4416817d11725eec02b906920e23ea4539906e80af1284390878f041e04ec025803126d205f471881af08a611bc02b845f02f641a428a928f289603bc9c144538aa21e7c169855b08de096422f845307aa44dc85f94af1a0e4b1487044538e4211bc22985510e4211bc22f85fd07aa15c4152820f227220e441695f91e8517f61078551051e1e7c39080ad08de0964250828500ee20ac4168837117244e4bdd82a52ed241c22b8c2591c0515462378fdf041e02b4409872088a704ec7a1420f88de24a43cf40ad841e02b2168c20f0aa2017c39084a108a6117c2378fe70e6a13f2107c2d1052609642a8868908be1e7c2ea820e860b41d40a6902285a31bec16885fd093215c409c879f04c217543a7850f060915c62b885508bfb0b442a8879f04c217543a7846f0bfa18fc833872108a6117c0a1888312a20f522fec46f1fbe15c602f87210942114c27ec63f04fa0aac03b8833105620b4923890b1046222445c82df2abe0b84b488695288653c436b87dd08eb154c5ca885a85a3154427e868705a2117c1498259093200ec39085fd027204ec1ea850f00d2006c467919d0322125c2b8865d2c190b4622f85510d121a1c168846f08ea3d222fec68908ea17f2343c78f08de3f7c390847520d609f49f9882b106e1a1a3c7c46f1e851a1e2a8845f128a252a27ec6870e4213f40a486a289fb1a1c2a8847509fa11bc7a244fd90fa1754130872108a6117c0a1814d07aa11bc79b829d0c7e14f427e95ef1e8d1a1e2a8868908ea1e3c2fec45f05a24e5c390868710fa11bc0188073105620dc8cd913885a30a4c9cb8259007617543628c6b272a08642d7939923ca07d417b85fd05a218ac1998ae92e761d2243ec46f1e911e3e2a884750e42117c3c783d508de247c0188073105620b445c887d12b225046544959906e15442298959274a4edc7f193571d9125662a8894512532504771487d9fca41d4494950310fa3ba248fc45f0f1e0f54237872108a63cc47a2863f265213f475993571e8d1e3e390878f247a20b445c8833248e00c41ae846f123e25647f096f1204125663908925a47a20b445c9630923f58c483d84750f2641d4474c6c309bd1e3e39084a108de3cc47a2827d2bc11cd649290768dfb0a3c4744625a83e1ac22a8c625015a1544ab8891e8aa3154437e813904b21e3c48f86c50e69247e2a886fd123d1e3e390846f20f205247a646fd91ba1aec09c82590dfa1e7c39ad78109251bf6390818908de10a22a8c6fd0aa255c43cf4687a72e1cd22a8c6bb0526096423785510f1e175463593952f02508c29e88cf04b200ec03580c727851546390855108de117c0c483d50d760a4c12c868718d64e548f282f7054a44e495e88388d0f11bc343847520e91a1e390846f0096117c1ea86bb0526015c25084751e92344c018945b1c624da4415907d02fa20dc89c82a505ee4f6c34387c11c7e14f22a8d3970aa1255e89894ee92ab4dfc034494da6fe44da43fc87f02923dc249cc16918760c9408497048c4b11bc836846f12721e7c49f86248e57175424c82610d6e190c395867d16c64ce49048d148c4b41bc13085d50c4a4cda49cc45f12723afa492c14d0286052482083d5124a3d2a49cc46f1fbe1e7c2ea846f04c21c844a6893920f24ca40a6814912aa409a49cc94920ce1c8449c901e92ab1d3c7a64951829a052481e94111e6d253622f894b928233824a4c2610d6e2d8c2ea829d1676314499c4947954a0b6c57b493b806253ba49cc14d265124a63908149265124960848690923f11bc23a9082923b1e746484909893257c247ac4d5273923ce94b8b892721106e16086bf0586096c6c98431084a094c20d48eb96f658dc9f896ca91d354640bb8325002d23963e885a891bb190c24c850f092d22be14e977c860f190c35c86ac84eb0c1c13a46418a0a190215ac29d115d0ace15a82b283131aec321948b03111cae24c86b90e55236e23e8d7e91970054a58475d8c8e1d72390c0570e41231631f96ac9183361c9cb8e32917f4e5c78a48af8d72534a44dc5a3161d22663b686f4912f164464748958a2a5dd2441c54f2c5113f6ae184fc90fb4d5c83e487b8efe205a431c58b1c2921864168867168921762c981432c4d14c63bc853124b9213e90e88cb0ef25a5c0a58530803f007c87b484d8b16323a424c597191d209e0a69036902712842e5480fa50e005424d94691013143c97c405780ae547cbf44807a43e5bea400d3210552103cab447f5907a0aa496747ef82c6126c726405780ae1a8a293c1552605015ebf4852726060a4401f807108be11d438f952100ad149e22f8527231e3afa293c07108be1fd4bf4852708de3d0c7ef87ef04fe20023f7d51b0fdd2006025863b09424bbc29593210a3a48823fed6fb0a422d423fdc0a7026d1fd623a80568fdf3b8c80f935702961de483487ed8a021614a9c95028f93303409947b59bca4b2c6f5417982f242aa3d9c16f26bd1eae20c8d8c8f4f164c1ea4527a312149a3d0c1552691149e293879f88de1e3e23a906a8f030424b9090da8ef712343bd452780e2117c2ff805702ce5fa4293810919d91dee3e2819d0b0109a69aa826912851d7628984968eb3504483f47558d82509a3a7c29d2b7512f6397809f21c630348d99637097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc9ed87bd238526a65c789a893b7010400d8021013a5ea410a8321069a0aec93d49d98c861aeca4582d3153e0a4cb3989d7013a5eb24ebc04125aa27524d3c293134d27561a693712a5a11a24e3cf751c8a052c75749c183261454a45813121c630344ce8a95070607744e182fe9253190c35d948b1252271c4e049d380765caa4d9c9b5019201921fbc9b3178e0fdc5fb83911801273e04f82d3153e0bfc17c89cf2976035cb318468939f14543dd919119f2068498549cd813e0a4cb399793099514be297882a9397120423d8dea9393389423e9084938f0a4c35d8333135630ac4e2c20b0cfd2706149867f284647944e082fe9387095c9b88538937326e40c492348757270c1d58bf9073a30421d5c3ab074a2fca4e1cbc517be0e845e64929937a190c35d948b052619fca11821713820afc0c8892893835ea44708d6e937b190c35d948b0526005401080a3014e085410e950b04ae5ea415d8e6893731aec4dc817b137a26fc149867f092230ac12b853c937f0a4c2ec820b23aa0bfa248c4910cfd26f64dc817b19a22e944ddc29314ee269c53d83ab07222a344708a7c9373190c35d948b05a62a7c14985b9246a014c4dc8329134648a49ba49b9852609644d5805312e2010404f92d50c861aeca4582d3153e26e44da49ab8d760afc4d549b984b216e41698a9f0c861aeca458293042e1764b1a89b100a626de0649374936b5324a889032936710245f88bc69363027c02096e101b126be39c84ca935b2b8455e83ab07222c4c4708aea93574f6c1fd82f69353374423d8dd8934f1aec15f93db07f60bea39cc6430d76522c4d282bf0e712696b0d937108d1268e04f8329064258d441d93c326e2176c33f44e5ac8213924d0d68f20c9267e3cc86f8816f02dc7ed499d981a565464e499b8c861ae44899226933305140a58d9e932f40342c890028197493c2c280ca93271a8466349918bfa0d1c27b8b98931b164cb7c498bac6a4de24c4cab3156a0e2455b43598d420d623c7c18302821e3a4c2c6b90b45260e17e90a292ff31b477145778aee11b22afc4e30abd25f62d38aa492f7164c7284979905620dc65d4977808a06124a1c23f128525d69cb8fec92e7164c786497180721a8a4b7d415279a20aa4b6c515152a30349e0485f90be241c40b4421989610824b5c2a9292525a60c191c88a671334299935c92cb00dcaf6451f889616a428f48cda8fe5a9482844599232233422c4963a01a3fe4b368ffa92c34344872966d21b1257e5cc834c92bb0534b13435986b211b24adc33709ed25662c28501256e540a4aac4a3094e3bda404ce3f1011254615f842b05f5252e0ab966891bb186c1a648afa1c20294013480989320564404487d8876168a409c6b90f2631c239ac29d2c411abe33d86258aea4712265c67f28464fea22dc8af079f12640ac850f0e6a19f21e2c03b0212486c0a9952f03222daa0ded18f037909be1e783c4837b015c74781bd0d7609bc357825b18d61754b9d933916c509be0de805708be09bc35786432592116c24c83c484df252c357826f00ae40e40de82930d76190c2ea92c929b6096c24c966f09963e3c82d8813105620dc43e44cba8b220ac319883701c61892137c057207206f4321894b0d5e015c964849911ba132c415883704dd252e0de805703125f0a494c7f5026d132e14084ca91bb3ebc82d90cf05023e22299d60b0a6509be025805708be09ba43ed15d227205f415288558a2a4f6c60695ca8f1f163cb3e426f84de3eb49b695d488b70c8c77041bda31e06f422d47358f2e1e149b193c28b5b40643c7457f893219f454e8544837b15fc46e81bc8aff514444641bd80ae3fdc357887d0e6a06f402b857f265205342ea903904c21d3a265d565226a3e3a137cf8f26da4172134c19d254906f602b90590d5e1cd443e827d007201342d686b70c86522c1348057226a20cc418882310ae457c7d685d504c20b0c3a7903904de4f6c04b817d1a5e06f434787bb219909be0a18039009a16b4321948b054a215404f802703da09bc1bb97d1026e431424693270559118e26584cf08c51cd602b90c30e6a223602b90588e6b514402b9059111a1cd4357935d0b7624a24a4c48d0cf924a635b8261007625245b18ae912a9165620b8595038d247e2c38e9a911b1abc02b94eb1d1d21f602b90c290270a04ab247f5981a4f6a3c7c0571fed1cd602b8f5c8e431fd4a8746fb882e0b8496b81c68d5f015ca4490c68beb17d42d346a3813e009a343c7f1285919760bd8a75040629ea2fed5eb0d5d15fe02b8efe8aa340e4164970b1ef11286020809f01ad116e02b8e8e83cb168c0f242f385e653c2229c29d2629083e12d8d92815b0a3c12d8c5280df116c2bf4057afd2015c3cf855108be02b403783d4815b114c02b8721015a1544250820f174a08b4bb6882a89431c8405684a10d46173e14295e088a7015c3cf855105a6156c390846f04b20a3ca2b83250b9e175ca8985fd0272050cbf596c71a9604142298b7b1a0e15c63c486f9069a0dfc1ef44538272342c446837d16d5015e22987210aa21e3c02b81471749015e390878f006215443cf845f00ae0f54107845308de01cc415883722720a9496d90710e4200c40398833246615443cf82d30ab602b4237803b174a341cbfb8bb720dd015e107804b0e42) (ReplayFast.packedGroup 6 0x357215dc1b928763e14350961c835b092c05f86b908960aec2f081ad0036511c02e8673233248ac9bc84a1290a16ac2fc8519024e0c345af86f3062b357482241ad84960aec2f080bf0d72190c0d6809f0a5a0c542d383a912c10cee4488afe862b16ac4b68546861756fc64e86e105af027c4fa41ad84960aec0e085e1008202fc35c844b0c860c2c0d6809f0a8e4b54296866f23320b1c2a085ab023e15444d78fd7208a2f5c57b8ad105ae2af2185c99328750aee020824b017e1ae422580a90c86085c10d937f0ce619c401081f326f20aec1f1830b024e151c2a885a7196e3f5c8228af715d62b845898415062a56acace430b86660d0c4a842bba6f2092c35c81b90c860c2c7be824b08960aec09389ba857718042a882bb20710c2e04883592875035e43d932f102d02fe310830b01ae190c19d840300a601042dc902d2bf601a405f88850a5a1b84a11899d2b911bce5af89030de5188606b80530616010431084cb818a031c2658064936f26dc1c894ac936f2b741ce8ae692932b3415746f392921bcc604494992920e841ca8bfc92932fbc1c78bf28c430c2c06b98070c86522c04f804125aa014c4b889b71369039e0658b0e81af092c07385e10c42035a442c4032916438c3e1c3831339035e12580e70bc20ccc1a0830b0082086c01087c3134e135c44280d703b61d2c3a6870f2c711f0e020824b01ce178410d802113720c2c2dc87c3296e035a3e1c6430806522c3e186b107fa438cae4871912911f0e32187bd181a1f0cae489031291039e12589b90616190ca4585b9137e039c19080c526e227124eaccd7139f2ed435849cd803219fa4e2c32921c60064bc249c3866a07cc080821a937f092c18589bf01cd27067c29318937f26e4321948b0642031402092d5134926e619e89b8937b335c16386b0937715444b0c9a9207124d681e90450b163572073c30b02a6039a42ace9512c2417a2a8cc55126a0e3c1d08adc8233207c3db932e81cf0104185824b0b72027c96a89b901ce24c4163811927b6215406b84bd23321b949bf8c3108d1046604f804125aa16e416393db10aa303425e95c90e32523c5ea40e78496027c02092d50aa24664073811906e6135a2a8c24b013e010496a89b9094222142a849b9866209ac62d4885a4564dfc4f545518616047c125809f00824b5444282c727b612844dc81c104d60da40d687c10f76240c91a85509373092c16386432916085c4dc956d0a7621924dcc3751349154681c855118a9221618584a1023e01643f3819f110926be81c8551156e2b7c1c88ae69347561c7f244cb83f2009a185c9a30c86100c2658329291616e404f830b13e9268e26583210616190ca4589a3013a17cc1a649a389960c2c19086432916275a080c1c1020209aa265c4cb049626bc02989a308d2027c02080d913be14b433f49af808217844d744cb8c86522c26586bb9372093412e979716ca014c02086ba93730104b6d821b004207cc068810d26e5132e2658041135f4dfc10d801713d6135a4d3c42f2e1e0fec9ed49a38c86100c020821b002e46044ce95be8807101c20186b092a30104135821b00425fd2442d31708d11ce6a45884b08824964080d12502011aee04e952d020a03b407b44cb8082092c04f80d125aa466215dc04113aa043491a424b8d760a4c12584cb057626ac15f89c48997092c26586bb05a62a7c4df89288d1f3a6c86b8f6726ba41922aec55d1d22052c71e455d829a051c7af42bb8496132c0c486430d76522c1698a9f0526276c19093710576176c1698a9f0c861aeca45832126e20a4c2ae81f90c43221426bd47d08590aee1698a9f0c861aeca45824b052616e44d1424b89961aec149895109960a4c4dc90390c861aeca4582d3153e16e412585d9057626f4b1a89c326f2270417f940103ba0ea65af89ac857740e41698a9f09ae0ea415d44d787520a4c35d864326362764a458c0d0252335c4e196150f510ea614988e113d2110c1d442bb85261aec98d89bd0261092e12584cb05a62a7c494424b89960a4c32186bb29160b4c54f89db13ce092c2ec89e51386010406b82d3153e085417f82f9003a10f40e782ba8497132c14986430d76522c1698a9f13b619fcb399447042e092cbd492831de21c6439c89ec899726e481c86430d76522c1698a9f052616e44d384d702f6027c02092d50c42033c19483212c6a4dc42ed867f09962734b0d922d0df21dfc2d38e8f1f5a1a3c1408bda8c43135c0bd804105260b4c54f86430d76522c04f89a7135e270c10a801d0b721764b1a862125aa273c17f82f9137653241b594bb160a113c2d284bd102926ee14986bb05a62a7c321948b09ae05ec04f89a7135e270c0208215003a16e48c089ee935f135c0bd8041013e4b544d386bb05a62a7c1499673135d247e748891f1d25135e4dd84d705261aec4fb89bf0cfd27de61591e5299d27d6b1a813093e709644e949f186d601924ddc4d719a226e44dd903893b326f409a44d7934e190c35d948b05a62a7c14985b91346010414982d3153e190c35d948b13b603644ec85d92302135c4ce97cc93df0efc23442bb857627b6b3180f693d7592c23449e98cea15d48ee49e780820b4c54f89db01a227962f9928293c71eec2cf881c93c313cc23449df8e32598a4eecc2518421f6c60742bf8d76)) (q (ReplayFast.packedGroup 6 0x206c57487bd0f6e232cbb840af8d7216e40578a9907c502be32780170d72008c3e186432916523c91b8a8f062202bc1cac01b066347b42344311903e59343af83cd173102be0ea813080470c4405786430d72092c1ca80230bc21ce419887f103d2047c09094c10cf62a64080837106c61fe23ffc9b713111fe62168b53136e25823f8c5e10c861ae43f8950513791ce63f9844119ae09aa198c023072a02bc32186b903d61fc466b824b04d60cc435c85b907c5008e1ca80af0d72005c125864300461ce43fc81cf23ca1fcc217937f13a91fe600b864303d20484a60867b042e1fd657484d68e731ae440184d680470e5405786b90496190c39c81eb03c61fcc66b80230d611ce61ca80af0d72190c3f8880b19ae1ac40f0824b0047008c90543958d72005c3e140af815e0c4601d92de840b2ffc5fa8395183502be35c867f0c86523ca45801704961fd405787f9040608140e085e10e720c4419e89c2862348ac18847398c86193c0f58a8f0e711fe600b87ff015e092c3fa86b9291e190ca4585f306222ba49bf8869039e10bc3fc89ce90d3005c35c86432916523c3fa80af0be60c4457481e9023e26ea188c81f102a073c60681372d4e0c4492c47ff815e005c3fa86b90c86522c32781eb03c610bc2208a8f0fef17cc4d240af84961ae433f85f3015e07dc101820504d648ac6208817181a26ea057c6b90c86092c00b87f50be6523c3ff81d103ba0c5426b8ae90fee4dfc2a880af0d611ffea4587fb0296590ca8e947d24b21fdc0f086b10806063c16347fb885a2cfc5c947f58d721f0e668817b1511052e0a58b968ebf206c40f87bd10d11cf600a96ee824b190c33d81250a591cde54c8643291616e439b871b0d5e14f487147379532190ca4585b91196438c38784d68e3316e43218a932c6a1be44ce87fa8de740e481e87ed208e11ec81046bb9fc2053472a414b90fe390c0a58eaa83cb092c2f088e1231a3cb40c7851503c91886019930c87c7190ca45878b0efe58d44ce971e8047190c2dc948b07c623840c78f2d025e145c3af83110046232a300c6430ce60064092c125298116060dc85b90c86085c39186732c6a53022a0c5910b16442c23d90728a335b3423492a523d9144e96a8511826e30344ce86b107060b1a265c05306b200ec321951d0996232cb6684030f8604ca265c131026a4b5490587f487c7100c6fa4329aa3a04c439c88ca862b0c5481c42d792c63f720a9c15320ca382442a415393962722062cb09171502fe4658136802f02fc0dc80c5002e0ca40a99229020617cc23392830b720b5c0c881e685af075416b4153818a054c1f144bd96be061c87e44a195e22ca41c78afa817b2bfc05e8d6315f50f8e12580bf0d72031400b8321082a50441f1441583c65f4c0f543e3930a02fa1d5caad0e6e2aaa1adcbdf17ba1f845e6432d80a61a7c8b9846c862b2ea481f430b89da1444236869f0b0109ee806827b2089005e062920d018a054c00b42bb8a265bca0ced2352199034634f832d08d9005e06280bf0d72005c06840ed8aa2607a068d41106b6584200bc0c5017e1ae4020824b01da178420383ff07f2067410b821b0ce2008400b855101a240e40ea9573126903b60768643049606b406280bf0372010404f92d52e21031602080c500a60aec2658315017e06e4062805306b20aec19485b905ae014c1ac832907fe0c2a18ac0bf03720314029835905760c840208315018e25c40fc92e6862b031405f82bb0372092c321831486b31cccb2a43158642010404f92d5035a0d345b596ce85770314029824b017e1ae422581b9008216e432181ad05760ccc18a85ab0e9a0d6404f83e30a5a10546068127298215f43378b5f06760eac82244158b56112cb0f8b5f2ffe1cf47c343e380a606e402085b9042e0194339867101924de41d4c7232c690d662d5844b013e56fc16b928f01a20364606871916be45e419d873d0aae3f4218ac2bb049602fc35c844b0c86101c1ff83150242069ca6085a70ce619bc10b8551230a0cec82243158576190c1258041035a02fc35c81b90b720ffc203844b013e0c2c0d380d90e26169c5af97ff06290aee321824b008206b40628053017e06e435d809f12e24b544da80c905760d6429696cd13da460438c8c9d2c5e57221acc0412e550aee05f81b9018a190c1258041035a1aec04f92d502425304339821704ba26920d6d6651ef9031605f81b9049616e432181ad06520c84062805900ba09ac4678f7d0ce6262a062c0bf0d7206b448883290496112c0dc85b905760d142f0835905ae031406784bd21c600641c18cef0df24e2c1d4435984960aec2f08345017e1ae40d689110652112c0dc85b90c86101c1ff830b024203140d394c10032169c33783588617027cb1a8134857706b402082bb03f21a8a15dc0bf0d7206b448883210652092c22581b9008216e432182bb12623df418580c5018e12f496a90e300320d34470930b075316ac1accb5f06760ea480642bb8d722444190824b0372010415d80c525aa586c23442bb86420aec35c81b90b72190c7be835906420ca42258041013e58d496a8019278604d4163834d181a06842d3833b201a1ffc1d484e52cde247a1d4c5a712fa2bdc16d8abc86b306e481c904517ae0c84194844b0082027cb1a92d5026a0d3460681a10b4e) (q (ReplayFast.packedGroup 6 0x312080d045138e5ff2068d75700b7008c088824b020219bc2ba91c526f219c43b6805b231a190c0688139024e151c3ff86f281a3005c011824b00b6463408881010ce219bc2ba91c5023a17849bc944701a21e8c37291850c86151c09681cf03c246646188b98839f33442d38b76825b04b43ff90390b4624d208ed045138e29fc53d839d14ed040602d86430496005c54c85e102020cd40888023023a05ec1888931039e460a0a9c15315f107461ce8ae2839f0b1c9ed86870eb6159c2b5974f2ee107062ae903882a72c8c3ed8b26823b016c321824b15321784080836302220474246867b0e7a4f0a08ec05b0c86092c00b8a990bc204041b783350222008c2a3830d15121ac466881e5058d04460a9824b0046016c8c2918d0c86073c08e8127181a048ca6080bd0ce606b41b18209022209aa0d6d04504f62adc6d78ac4823b005c0e7817b02a6092c011805b230a17848c681c11532190c0d681d52c5e047409b8015004208742f98422823b04e40e8811d032607a42a8836303f208249b8802683d341145848c7b0de5075632186730406151c2a8830d017a41120e7c1530496008c02d9185231a005c54c81d3017a30340e741d3a08a271c0e98a7f151a080c1d08a7a839f46142f0918d039e04cca25848d2c5e0c3410180bd0aa241120e9d045138e29fc54683a514ed073e2f08643035a073cb178135002a008410e83630fed073e2f0918d0ce6080c9bc8551025613d4822822f245602f20a9c64300b6092c00b8a990bc204041b18371066a008c8c680eb0aa230343588c19058e271c02c8091023e2a22075d045015f2c9459187e115f1016e1258017004603ac121805b065202bc47f81d3150621c41a183f50182232c09740af802e008c02d917b049603ac12180af03b607340a9962f0a7a04dc6068221017a132a0a9c017015e03ac3399379024e190c2a3824b04f2016c011824303b625842508153039e1f943ef8afc839f2bac57b838f162502be02d824b002e008c0758243015e58bc10b853d15d215a4098813503aa064c606833b138e0d6a057c0eb0ce6092c00b80230486190c2a3961101d619cc9bc8643049606b402d80170046090c54c8191025a04ac27a80af06ca4dc400c40af8496005c01180eb0486016c0ea917b0981016e075801703d2016c338940c80b707a4204824b002e008c07582430c860f8c0e79213046e09e4339805b26f2151c574812712c221e4057854110aa247c16b8b791c02161c6ff4237ac5e085c29e80df026d016e1258017004603ac12181e907c6073c90986430ce606b49bc8547024e2c1c1e6860100b608dc35a84650aae12f21e6c02307990f8e0f4824b002e008c07582430a22078c1f185150b4514461258017004603ac12183f903ae111c1b0836d042e4dfc3399379025a0344260c193079b0f345af8878879b4114584818683d3092c00b802301d61304194851103d258bc10b853d119e04dc5748c0d017a403423586a104f62adc55082d9156107a61258017004603ac12184c10a2207a432186730799144601180eb002e0ca412582430c8604840c994c10ce6085c4678ae9099602f434f846a899709ec057435b9fae4114584894706b5130601180eb0652092c00b802301d6090c0f581e109962ba4260962f0a7a15a409a856f0a2115a653f8a75150e2a345458a770fc21712260c4c101d5144605e89c72089132e1258017004603ac12181eb03c2085c260c67300464de42b485a28487112c668817b14fe29d454382c904860ca454683a114f62ba454587e10c1e3f4a194c6710cde189410b42439fae36c41218f8c81d7008c00b824b0f860ca407588ff03a6077c1b589a710e103ae1948643098204e4075876d2502085c33d854726f2049c5aa86f2870726743b3838319ae3e2a260c329002e008c8bd814ba8fa052c54443298496005c01187c3065213040e784cb2e821cda265d18b0c8619f433f848d099633641b089a68997232c9bf8137133a1d9c1fa89ce89830ca400b802322fa51f40a587fa87c704c409980df11950ca6125801700461f0c321948b0b7203ac18881e915320ca410b867b079b151c2d143298e36471435796350ec214f409b43118c86100c0c9818f285a335c90586b081d7005c12580230f86190c33e848d0fea17cc32188cb26fe11a407589310a2103ae0c7920b22e64f6a057c1532089008e00b86430d72522c01180af0076014c188836f049a11a407595bd06524bcc92c4329815e008c00b86b906220dbc02984692b7a03ac934864306521e2c3bf844f13c626748f684f70dee13048928403026d0ca635c867f246e47b42964311815e00ec01186430d72522c00b8a930f86041c1889259018254ea188c0170d72008c05787c30c86522c19481db039a0c443c5877f0e310ca605786b90496005c01187c3152616e41f180531526190c35c948b291e48dc1948ae9139a205c8f687bd173244ba194c6430076522c4a48a93099502be01186b90496190c057919906de178419e8100815f092c00b86b900461f0c321948b015e074c217844112622a649b883290fe626f2194c6b90f8610bc0e988ff291e0ca44e680e501810ca633f864315320ca2057c0170d72008c3e18643291616e405781db039a2a64188878b250258d410b867b29810c4635c948f103e) (ReplayFast.packedGroup 6 0x1eec66b81250e96037c1788cf90201049672e8027002e19ac33a803b00a6495c09185ab0bb210d409280de8247014c1ac803b053a190c09182f10412019a091c05300765d5c10583e103b6019a04ec25d063a10cc0878374804f397401186750cd6176400b8643004e06243a5809d05e2048c922844c82475ac472e409d8076014c92b86750bb20d6414e85b92eae082c29c83d90246028404e950b06fe5b320e9c4f32995062600b8e5d004600ec02986750bb20a742dc825d063a27c41f0815d02470f6426c9619152a535c8d940278076014c92b848d06b2204c0c4826903a645d43e0950b09da2e642bd912f03c2065cb66834d08660dd2011c0170246008c43e85a4804717641008e5d0e96190c335812305e200ec02992570cea0d641178023089a205401387b703e6542c1a684f128e5008e10086430cd6048c1788e5d0076014c92b8359002e0a7401183252a260d3408286908047005c72e820102464e5c11785d90076014c92b848d06b216e411b85290c1200840118130846f27cc72e422f802e19ac091843b0255082608380c12a2644ba100c1231cba014c01d825d13e1048e72e803b00a6495c33a866b091a17641ac801704021d2c09185a30b4a205c64c80270f6e1ef426c802103e6542c9bd834c8247005c72e80530cea0a74104820b0a720f6409183e08413176410080170e9619ac33a881f16be323414e822f04124032117c0170cd60a7417f4213853a0822100ce5d00a6080492685a48403397433a803b0cd617641008125103d08266078bdb05b62eba100c201002e0a7433a831d07b20ccc3358643237a26f4b0c89308403005c33594d083ff440c23d907083fb190ca45867f0f322c6a0f4c3690e6907964889185042d078618e8201042623720eacc190339074e335848d0c86335c54a86b127ea482a0e7c02f006a00cc6b841cd89ca38ac7dc41ad8b1e161c7d7414b8b2e595c2c58fc4825b244490a821682572d7c5874127a58a577a08ec11d0b0e16447fd411da01e162c7fc40278f6e1ef4a859371004e0294261895e81d72aa456082d515a90396493858d2db103565878b270faa2c92011c3bb21c5005e8c785b9002e176472e803b01ca005c72e80d500a60d642dd824b037a190c01182f101d6049c0839757023a5b32093c05300760d642dd81bd00ca07ec08e86232d99008e00b8e5d01aa092c0118126824b113c029890700c9008e0298359007617642dc864312924934195812b020e008c0e681db01a24bcc2468679024a146429c40238b7606f4096811d004504b609585d900a6493419583590b7616e40de8643025a544c08e8015110a44ba096c03b0bb216e433c80d08257014c926803b06b217642dd85b9037a190c032824d03f6047409580d10c4658d429c8675069a38fc0918524825700ec0f084030c365b32093c0d50f85008e0fd805306b217642dc86432c6a008a092c0150a250476327893f0ab62a146808d4118e622aa088c0cb207104060298359007601ac23481fb01ea5b3206ace5d01aa014c12581010d7240b4225410180a6190c178920d01d700ec22290a724e9035672e80530076005c06a82010d45035672e803b002e17642dc80d501cb19ac06840d59cba014c06a86430b72005c2ec80e52a26014c1ac803b12e2027c97981fb110a26ca072c03b01c9035672e805306b2005c2ec85b901aa06e4335898a81ab005c72e80530076035407289e9263626c2072c1ff0d45035672e803b002e17642dc80d5089e042406f867501a1037e40f8523102d0346029835925e6262a062c90f073102f660689bc80b72be438a8b24802b0054b51402384ba00ec31196cd0706100c099401780b6014c1ac803b0046005c125864f018a03ac57481111856039406f817b035e03440fc802706ae048c080814b017a411413d84a1156e2b1420e8ab482031a7c3e2971281bf04040fc8053022230acb178ae906b20d5c08e812501be0fe4099411d865a1f22080c053022230acb1785af0076019429e87a92c1e04c2072c053022200ec3218673040607f400c937900ca1864072812b0c02151cb08811481d7005c062805b0046092c32180eb042e4614080813902f6136408e876d0cde4de42a381270b462d7c3798abd15d60e44570411d8076087401080530e460474096814b83b2019a096c0bd035904760dc805306b216e41968c0d21c5040601d821d0042085c12e812d0cde040408e84472e820fe4097411d823a17e42d18b5f1ab904b601d821d004216bc10b962f04ba04b43d4844a825b049434f926881d7008c02d80c5002e19cc9bc86710372014c1ac85b901d6461426c83a8824b02f40e9410180a61a7c270846c81d70314338805b0076014c1ac8023002e019426c917b0b01031602d80530076008c00b8643018a2ba40888c2b065619fc370820302022674032947d02f6076c0ec9103191a03ac25087df1649044601d825d06ca0192080cae90406052a062c05b00a60d6401d8023002e092c32180c50cfe508c10e8021092205ec4a483110a25031602d803b00a6008c00b824b0c86034412e81f70202031409286230e9a03ac1c185508203112c4d3884a818b07dc12e823f0076014c1ac85b90c86188c97996cd0706100c099944b091a58d433e870f0202054cb088cd10bea197453f8a7d0712)))) (q (q (ReplayFast.packedGroup 6 0x18a206fc0e3119e024eb9480928033035c00b864f037a2604067878b02321adc3218021291647cc3bf86f90baa0ad44ce8913060e4f6c06f867b0c0a131400c80f796c6087c02a852c80331d0cc0f823900aa00645aa40df8232008406b80170c9e06f44c0826f0baa0ad410e40d7819e046401080170c9e06f44c086b70c86522c99b826f058653ac2ea822f00760984157810103b6169c0fc93db058a035c05582c9179a19ec357857504364c1c4da817b19a2147a06bc2610baa0afc14e8787167612345799724819f04640108643002e193c0de89810d6e522c99b82c329b6033c489822f28c2037c3a180e90699033e01081190d6e190c26f80170c9e06f44c0948b266e09bc8a4946116be168c0ed80bd8592303a010c0210bce008432181190d6e175424c867d259202f4996830c814b2c3c59187d9164d008608c86b70c86035c05e82f1037a005c067864f130200843dd80a5205e111c1b48b62814b1eec35b864329160bc48f985d5057e0a7426f81e903fa1234135844d042e511c10f84ef014a065c2bd81df01ed035e06781190d6e02f406b8643061e1fcc010430f81ae02f406781190d6e190c186c02107f650b2185d6651ead0b6ec0188ea85af4e5caf342d582aa203a163c5ff061d092e645824a83cb45d40f242bf8baa114a15dc733077d0abe2e482ae84d70d8425c4269895e1a5a12ec4a52ac5093e5a590bc849b06e432f424b82ee1c92121c2870da9088601d871e840318ec42140d7817a190c06781190d6e536c2ea867d004206f400b864f1302137c24682f12916303406b873b1ade087a06bc119019e1adc2ea80bd09be190c010902f0c65033e05e80cf0232175435b825b272a201431940cf823202f49ca8c6b07960afc100834e81930d2411040bd823208bc39581190baa1adc1178261281e47cc32781bd002e2604321824304960ad405e87bb0a76335c4de889d0192205c06b878b0499032629d81190baa0ad435b940f23e6193c0de80171302190c39f80c90576093a064c8030efe45642e940bd823208bc2ea86b704c218cc12581190e7e1d0c35b85d5045e098415a940f23e6193c0de8017130209741a187bd09f602f43bf86f92c6a029c13484c7278603240678d1484d32ba426c88cb098d09768709136817b190c08c86b70486175412582b5045e1d0c05e948f0e7e06f400b8261281e47cc3278981137a1dac127c6f9049b029c442424b8232175411782610d6e18cc08c85d5045e098499c894c848708bc08c82930d6e543211bd0971d1a3bf482b8dfb201a25544bc9134845f06f400b914884430d141638252817b02f41a18382843b0464a7586b7002e06f40558ac0840b4ce48a5825f042d080608c825b052617544d5939511c214f435b94232f3206f400b81190baa193c4c0892882db42340b6904c8257168c09541f9a85a101c202809483e700ec48891f926fe0dcc03241e1a6fe49320edc3d51f3d074e0cd9722839b00ecab741ad807606468708068831b0bc4a4584411381062601d825d03f622bcb66414b807601a46a290e081d301340488d2100760cdc1a580e90c3607dc9734133922246148bd8d14815702ac7eb827d1cc9049e01d8347066a0934a8980c125cd049656186eb1589048e2088204815702ac1408e568233005c0de80ed919a5a9482440dd81ba33fa068d8191ea901be84b905708f642ea02ec91116160fda00bc64f002e017454d85eb19961d6c35b864323de522c2ea85b900de0bb43dd821f0c564ce4387937f171a1be2037c6b70c8617ac8f78ccb2916175499e85b9285a1a1c46187f32e52046412f821f09e233aa02ec64f1536005c35b86430baa19f424685eb1996137c60691ef2916017417687bb043e18ac99c88cb26fe11b48b9813680bb005c35b86430baa536c2f58ccb09be30349ca91ef291651042dc806f0f6e03442fe824f00ba2e6431591ed205e273407640d18bd60164161846d23da14b431587430e7e0d3427886f880df17ac8f787cb0dde1b844c885eb23de0164161846d178247b419b852d18c1005e76e8016804741a423d90f680430bc44de40178b72190c00b829d1cba00ec029835900460ad4b3a8021024616ac03781e9024a096422683fb07f20bc406882210616267a092c29d0c86085c3a7853d23ca0edc26c962f05764e24a74406f856a16ac01d829d2cea014c1ac85b900de1f1406881250df213b42bc4125853a0c9c3cc83d907fe0882037c2b50b5601bc12e803b053a59d42d7805306b227841a6406f80760a74b3a80530b721cd410b874f064e019408a960f09e601bc0e94123802e008c15a80210202169c72e8053161a048c588803b08d2019c8bc860d17c22c02091c017053a008c15a81e481a3190c3c3837f057500860108e5d0046005c14e842700a60d642d7803b2cea44bc03340218b72005c72e805306b2008c068803b053a59d40ab8021064e07e4b1a835706fa0644099402182ae00ec14e9675043a0f841eb80210f320df44fa818d2d99034672e8023002e00ec14e8217064e16e40688023002e0a7429e87351cba00ecb3a85af00a60d642468157024d04060e6814b035a46e47d84023804639742ec85b900760342013c05306b217cc897806a8047176472e805306b200ec00b8643091a19ac33a92570046009c0918b150b56) (q (ReplayFast.packedGroup 6 0x36e3ce801723ce036c1c5918d09ad036e24c80da81d71e74075827b158103ae3cb879d01d604b40a991e5231a085a075c79d002e0354087838b2316463499180eb154e04664d18ffc821f054c8dd891101d61ffc7eb40f5840a054a071d0651d3643ac60a8f0a81b7603c0a940a182d65ebc05084d30206036206bc28117c502de23e8d8880ab008414980550baa096c1028b6280b74c34241862680ab0a4c06b80551242067202ace5f01ae0a4c00b8055016e067202ac02100aa03543ce80d7208a0a4c00b950d00b626844e480db04161ffa06dc293002e0b1c17b40d78042035c1c5974100aa005c8f380a503ae5d1205bc42b04b202dcbca82f881af0084149801723ce016c0a940d58f3a1e1447081590a1e0d1475440c59582074457c405581aa01541498021018a035c49089a1018a0e2c21e97410526005c4e480db05ce037e56a8ac104da2bba06dc21717661c6c06d40d78526397c8ee86e9033a02de215843d016d031614980c481ab01541498437018b54340ce40558042015400b80c4819f2e6c3ec8b9e818b0e2c057d1e701c50156010801723ce0a4c02a805ba3765e848fc405596be168c4ee40218042536c14f8279272a005c02d900d015e00849ca805b201a005c16580552dca497c844405b802e00842ea812b093219f4bbf849500b503060628057018103167ed8e571d964e8c7fa405b80b6035c5928b270fa61f545918811161d03067ee8e5920024e8c76640af815e02ae7468efd21824e8c82b409da12a03d48314083a072015c80e8e65206a4e8c76c406f95522be416c8ad480ab014ca39803b04c201ac5b1810f2c0630c2010c12b0f6604ac24c8055002e02744598021018201bc07980cf01ae33a406f8083015619f43238b41217e111c1fc97448157199424b4083813a04ac24c8055004203cc06780d719d2005c060806f116619fc3418133024a035405580c501062232067c499092a1434285950b0cf9030602a809d0042005c459812b22fa033c13c80c101be0372060d18b0932014c01d924d088e0d0c08c806503b2077c06085491c6e2c6208cc20703ee19f4a9b97d72e25037e8c59605231a0eac216968f0c26394c5f440cfa316005cb0284990cfe4c6c34185d12646191c09980d7057611b4029918d01be033a06bc54503ba1532010c09d00aa10f4010839b052600ec12c91472f064d1a010c293013a19fc2e8842b087a005c23393710042035a06fc0d5018a258204ec119013a037c037c06f2019037e02a809d208a04ac00b819d01be09e406ec1ff01b9037e02984990cfe1a0c09983f70662176a037c06f015f015c74d8f0b2032419204ec0af013a45d406f409d802e04640958055013a244424c91750cfa191c4b08551193a0ffc2f088cb28c904ce3238c9d07fe0d1494b8808823304ac24c8293002e2aeca8681e503a904465658b9a81ef1a6c92640f59d32406478440b784b202da071c5a30149037e099839a81bb43ac7858e9b2746419206bc46b289a0be204ed175230a244401d80530436046c3a2874d08da1b944ad409385622b5202ac29d2636015404e872d0e5e035c24c957b02e22e1c2a594330126077c34840d795b6193c06b839b01ba0b446818c8119424064671409d80aa0a7433f85d9002e027424c957b02e22e1c55d934d2b9e024c213839b0312052a049c29d0cfe005ca9183e11832082c049409d813a109c14e80550736037cb66803b0cfe07ec31140d583ba035206fc09d086601541cd84270359027614e8adb00aa035c1cd867f0bb216ec00b809d242a082c1ec83e1080205a460c864f01c5027614e8adb00aa035c1cd867f0bb216ec327809d06661d1c06f80af01c7038c03740df82d20424b63409d80aa0e6c01d80df013a0642071c2d10d1d037e14e867f0bb21d1206bc29d086e54341cd405588ce0a7433f85d92636005c02a84992af605c45c38abb269a191c2a584bf2b9e583416580d7084e075cbb840d787c2306410580cf81d6403205bc20925cd015614e867f0bb2174400b8055161610cc459842726e22d7c2d180b70412499488a85392bb25b3205bc1870339015602a829d0cfe17642e880170e8a2d7c2d18c8d201a06740298213222a5c4c29c4055853a19fc2ec85d1002e10dca8680550f9a00846c98745289a3064049caa72205015621b867f06661d1c02a82f70416252a02ac333068610dc8db81d4804307ec12b91152f52083407a8cea802f005c0de802100324ec48a440198232008400b864f037a260435b8643291609bc8f985d500320bc402a82b501261e2c3bf86f9016e11141b48361042e19ec28b86048127046400b864f037a2604010826f0baa015415a86b70c860064178948b266e536c05b84450e760f1c1b6937f0b4a024c4cd40b78c86046435b8055002e193c0de89810042063400c405582321adc321802100320bc400b864f037a26041378055088e0da41b68b6280ab005c32781bd130204642ea8019004209bc35b864305e2522c0f494450899006608c8021002e193c0de89810d6e190ca4581cd002e193c0de8981019e035c3c581190d6e190c010948b23e61dfc37c85d5056a244c99b826f29d6006407180550cf6181426280f680ab1a1c055805503b62af455b8111081e02da02ac0e3058647cc06f825f043e48e402a8097223a) (ReplayFast.packedGroup 6 0x15407b87ad018a016406b811d1ff2140431f88d681af01643d687d1002e59843e68b2680ab03143e8801700aa035c3e6959b030e066491791b480df01642c584af0f5a22ec45b95071216231c2ee924b08da121c2af405580aa03143e8801700de126406b87cd0f9e5dfc45991e72b362aec0cc867d245e015c14e82110246407206dc63f0556218462e406f80aa162c07b84af0f5a03143e8801700de1f34acd8199245e015c82695f5117222ec46c9567203a2b6c06d406f80de03da06dc8611cd9035eb0980f680ab035c02a80f70f5a03143e88017231e036c6ba8187164d036e8c7939704ca35e423d8d8481af01548c78e5b018a463c132847d01ab120473b405d81aa031202ac0db00ba0152052cabb17c5017600b80c501ee1f4406b805d009a493409981871fae1eb460e80a5021e0e341cf83a718162fec619876111e630aa087cb9f02d63cd2052c7ad02a101763d684af0b1604ac6e54055814a036c00b80c501ee1eb4257858b02561f4406b8fd700ba09e4b368dcd030e015202ec0f7018a1f4400b806f0f9a1f3c45987c723ce566c1a081990dc21bb4a6d867f07ee17dc75b805d1b9e082c55340d781ee1eb43e880170526043a052c017018a03dc3d684af0b16036c09587d1014a126406b8dc51fae054c0c3c7cd2b36066475b415382a2239c7984151828e05645cf40d7a72e0a4c6e88abb01ad04ae3e8802b096e589c45c88bb105a236403a8279021e3f5c1d783a30fd1029606d80170fa2031407b87ad095e162c09581511fc23f5c3ba80a482a312bc9cb82931ba2378c31f82810a02209c4e893ac825701c401584b72c4e22e4416807504f2043c35d8fd6821f2c9c459959b05f5036e087801701b602ac3ce84df2b0d036e08780f7053a00cc2c584af0f5a1f4400b96270272036a087c64f127e031400b829d021e02ac0b8891d2af6337462385d10bb2191c37c84bf2e2d043e07b858b0f5a1f4400b85a301be309420491e728a6323207bc0af01ee031400b810f025504b63e8889a8257128c2c5812b025904ce36f84468257162c251812b231e3a92096d0270822463c73d8287096e22e445d882d248e49fc9f982e51bd2250c7a6410f802e031407b858b0946043c56d8ea5025700cc632410f95b6346473d829d096e22e4416810f20f2092c49d8f4c821f2b6c73d84b7117220b402b905500b20a7468c864f127e54247a68325268a37a492692932a2648e207bc01701ee432a081c7eb057a0ae4a68931881ef03dc00b810f020603149cb801708fa099423d8e22821f3fa4813918f052639ec1408ac08207005c80540f7818a2a7c00b80f72016005c23d94d104ca599c23790b881ef2a7c00b8fe9272e0356a6882652cce0e6a062c0f7018a1f446a38020818b03dc06a810f020603143d682290fa2005c56d903908220494acd8339183904965f588b317c9043e07b8103018a049408740e3850e038a092c7d1024a327c01041258042305463f410f8fa2193c6808020818b1f44062410381ee1f4400b8d53004103de3e8864f127e008207ac2cb15a903ce0a7950281d7005c78a40e396de44d206fcc251166303a06ec8611171036e8c9805481ab1f4416980c5953e0082058c6e724fd02be00b90ca81571f443ce965302e20a5c21b96692efe4ce460c40a58b46308c8f38c24814316444ae406f8fa2162c03740838c7e220a037c7ad00ab168c6124021a31e0154041802102561e7413d900d00de00ec00b80a104c2038c02b80ab2e5648245b140a180aa020c010812b0f3a09ec00b80dc810701bc01d8055002e00848f380830142042405787850f3a1e5c0b597af014a1be4a8581f526961e0429b91a718821052052c0f302a502860628021015e01bc041801723ce02848f297410a3606bc05285370a7e2a245918ae3162e2c0c1a886ff06aa02c40a840c5804202bc02a8017059619dc06a80de815f00840378083002e02ba060cb3516862e041a98b688143005c01091e700de054c041c083014209848a5933903c102868dd81f2810700ec2ea8677165a47e448880f680df0154010801702561e740378083201a09ec0718057158208dc333867701ba0f4407a9390810704ac037804102d600843cb879d0f0a015400b82cb23ce030406285d501b65d0405080f3269a1be49a583d103ea09e4620808306a214d4081841481b704b40a940c580821e5c3ce8785018a0e2c05080f3231a542c26b40c1825601bc02080210f2e1e743c28055002e036c2ea80eb014203cc9a686f926960f4413c80c081d7008402a812b00de036c2ea801723ce054c092820481b71e7402087970f0a005c8f380c507160284079918d2a1651f480340c58e8a054a037c0db0baa0084095879d00aa005c075900d04f6038c02b823700de03cc5608667021d01be3ce9045201a1754165806f04be30ac062866707a22d5407ac79d11c20d141e740eb804204ac3ce801723ce03d48f297412b4603aa07ac0f501b6008402a80170596479c0a98125025b01bc12f914a824b005c01091e700aa054c396866704f2175409580c1021f0f4422d40f581b61754010812b0f3a005c8f380f523ca5d0410280eb814a14fc1a8981e81b70084095879d00aa005c16591e701d6199c33b80db201a411408791e52e8205641a8410f80de080c2f088e116a9))) (q (ReplayFast.packedGroup 6 0xac63a41cba97e158491741bda8f21db412741b78c6e220a0d8c5851c1506b64b393d0833b16840b8843b032e5264ab981ea833309f4aa540d9a3da12ec06c41978b421e541514191824e3a3a0b1c1631d21063636f88468313011471a41738b4205c421d87952c9a07ac40f8373022d058e2e58f0082a75c1c6fe41519a6e34ec77f80ab2195049e25885ca80474314093802281d30c240748ac0826704cc2954147894e172a099c2351f99049e86280df2cee015c093412f895208fc158828b106a16ec31685dd0a0e2414486882d107e2f0a093d5d5209d0496158850682471c0c887410f806e248a073d4412035037e84e9068817b169407340ab851618dc15884b3106a12a48a98933128a4f2caaf8693044e53dc02383f3110d02864119247051618ec03c82a92e7242ca03cc28b0c765bec15496eb24c101763e8805500ba02ac06780a11f623fec20b80bd00f240f4225816316ea462409e8f60817b3ec408085a7219e02f40b98f61027e05845c540cf8156017402a8017014243747d88e931ff6105c052c2ab04fa218459040a1815601543e880a10b2e02942d480bc814b029402a812e815702ac052849922fd02ae02e90c5014a017402a87d1002e0284055903d021e43ec06f8139028204f4720809f2f224a5c0be903d0826165c02b82cf1d0a22f442c81c901f211f46c18053019d037e02e80a1002e02943e88055015640f408780df21f5043e20985971cea41fc0a082cf06ba22f401888591e8e5c24b4040df9d3e0316019835c8183050ca3691610a65029602a87d10202169c58740a180aa3ef402ec12700ba058c9af40798fa2030202ec0df00f2049c24c81250b1e017402a87d1002e02bc3d6812f2072112c16480a5018a028472c40c58fa230743e7977f0245028613c87d10592112c28788e5002e0282052c4990fa2005c55d8c1c8143304cbbf91e70afd01e6093849922fe049402e8055024e037c0979039082612642c787d1002e02843d680a5272e5f1406280791afa043c099407984f24e5c019814100f220c442b9681039605f494b89311ea203f46f640c5824e015402e812501be005c0979039018a0282099c5c31c7a03f42d48c1324062cf2062c4990fa21eb42c785a9002e054a052c01700ba049409380df00aa04bc81c80a10f5a104c3e882932072126400b8abb014a03140c182811c590286209858f1d3205040508f09272e381ca2c883110ae5a040e5817d01fa4a5c7b2412f8fa202aa06fc7d100aa16a402e81250fa201542c78127002e418c3d680ab2072104c06f4127824a163c02a87d10b4e049c05e83e7025e049402e81272072430c0998451028a1dd4be341338b1e005c86a8e990a0205143ba8620825f049402e81272072104c02a87d10b4e163c00b814720c5049e02a87d10b4e04942c7805d002e04cc0a881270f5a04bc24e82a102a72aec612412f80ba049402a87d10b4e04cc00b8151024e1eb42c780df082e3fe40958e58824f163c00b90d52002140420b81531d32050c09395c528da1db47b2883110ae1654679817d01f2057404f9775036204bc1dc931a82a7140400b8d55093a05cc1508f65027e11642dd867f0d021e640b082252e822dc20a8c58f0fa23f748318417028f1eb406f413380aa1f442d381250b1e017400b8297028e1eb486a906302a23a64a35813282a314043d6858f02862e2cae2815d1ec9051e3e880df184a10248f3959b191a12ac17b4133802e497a095d5d12ff5049e01994d8824b015402e8fac82235994698410faefe1f1c3b2849681ef22ec45b890b118e09a206bcba1092d03062d480c0819f176ca42405d80aa1f442d4805c818b2eac2108c1c8183126455140bd889602f2037c0590f5a128c2c588b700de541c46382a50bba48bc2b2846c815716a43cd40a18f1e05048e3405d8b162c3a02ac7d1002e06bc062805500ba02846a480ab1ff6056428787af031e239cb9e951d1d263d8420080d7207a10440a38b7523160fd4223837906da0dac0678111018214dc5c540d7802e3fec6a48d470fa21e7413e80d71c02061c14e8bcf084e049c16b40d784fa005c86e82ab22e2137c86c40ab802e017424c80c501564552050c0c500ba239c00b87d12e7a1004b8b80a70266043c02a80572e6a426a02ec055218a031402a805d0f5e3a7a02ec017018a015407b818f00ba40f4050847d2526385a050c0330b221dd40a680a109064c3202ec0c5002e015407b80d70c9e24fc02a805d200903de3d78e7520e6049481e812b1fc6556c91180f682574e5cb4d8de508ee413a092d07f0f5e39d409280dd01ed0496687864f127e040c7f140f7a9fa57d483940d7806609f4a778833105a491c48588b921f6129431f82ab0ca653c202ec0c5272e017202ac12b01ee035c02a87ad018a1f4400b971711ce5cf40538401024a04ce0ac97d50f3a2424a1984dd0e3a1c4c9a583b91831049681c84110249048e8f38123042219f2092c2d305560494acd81508257035c02a81332072104409580f70f5a03143e880170f5e247c2d180de826704ac06b805501ee2b6c7488e6f0a0211440994151983a462c16982ab2e1a2faa099c4af036d04ae07b80db01ad0476430890481af035c02a8ff681af031400b80d70156043e24c915481af01547fb80c501ae4e5c132839a81af) (q (ReplayFast.packedGroup 6 0x1e947b38fb521ae41940aa84d916c107ae0b1951b003207ac0b14255a57e095493487bf085e187c40e41eb8b3e055440681932896303454a40ef8b3e055428a819301de4a3a0f1c59f006e465c0848167196a123493c81eb03c6539422097e125cd09eea39926909e613b4139c5e90bde49641e4832e84df3d742669058839b07fc83141c7802e02720b1cff71d1e433400c93571dfe058c0e340ef81de15ea050c0a11065058e965801881e7434c7fc908d1e0212b40b14019800e463c00c408380ae426200cc26f01e6001c0e680190c9e24fc0ac8c8518d23a9a00cc0f31ce203cc74f80f3000e073400c84511d3a020c752426f81e639c40799683039b3a3c079c0f312820732136c04d2cca5c72134c49904d10736003826d01e60734137826b00ae065482b426f800e006410f80f284db03cc0e68007003258cc13694fd032a05fa136c195212103ce0e680f3000e193c49f802104d712642d082698f2236d212fc1ff20dd0896253978a81e707340798225200a3f7c80185010b0a065cae28f3500720424103422581e656240e640f3800e00640798f0f03fe43ea079c1cd01e60f142518f43175a419a079c1cd000e00641e2822501e609160ff8f0c844b3db4c0c90f2839b51840e6421fae6a5a920e6c007039a3fda0ffc2b1096618fc13e8861125a20e40ff41cd9dfe00640e3d0cb182a41620d6c14d172105fe02b904f209a2eb479f4117896216242808fa5022e232431b96c2822f060c2808fa5028a23244688837118e5b0c42c936d02fe02342b18639038e0124a2483f10819001e08b80070252001c08b81972cee5622094c1291fbd067680394412015065e02b8fec8323015cb3b8fec825311f46e54117800e3fda064d0112882404a05bc5010b0a458a003c0b7000e41b2061c0fd1e85001e00387ef0359001e05b8e71004602dc0038191022e03240d680c3032e50ec49880590516015c117821f0112128cb9a819f02524e7a064c4a31f3a03246f54129863a2b8c344816515820e1c4b3851b0f2a10d459283db15f22bd4384812910ea209429688ed126e2aa43be87510c72141459388ad0d5648cc58f89150ca9065e02b84a307aa3774064c58d0399030e061821f094603242c685cb1d79030e7258d79018638a208bc191000e02dc0d68117044a05c4287818f1e5a5c5c1bb831b032e37ac73e863b00ae415c944922f10660a9413941978b4252640cb97432ae61d0c8d241178322001c05b81ad0046089425181171cfa172c7774117af4e143c0b8951d1592015c2d094990f2a10ec0cb819d169607ac3a191a5022e57cc8254239a48e242c41b80aa800f06b4a8f8006804f14ac77140078322008c05b81ad044a009c10b8e71094612dc45c8867243a20b41c3851b051631d4002800729c646ac320820128ba1c143be82a7291a5672117d66519fd032610280c9051608ba102c1650a1e0812013c19100ae02dc0138195209508de2e58ee2804f08940c88023016e009c0d640c98a5638a2013c4a31ce25e9c28781712a3a2b2402b8237043a00ec06496cd004d08de2e58ede846b0434aa8422f894612dc45b8837117220b463a93f300023c9c9b68eb2844b02dc10fcb831e710876771906f106a12a4097861120d5085e2c68f90841b07c4ae941dd813e5b0416d4191a0b202de05b94c3016e026c7898023035a064405b820d03ba128c25b88b7106e3f040c1896a841b5d247da81e128823a8c60a9104841711f40f3c09b1b2902de0d687ef016d030e02293fe816f064404d80b70046030c71784a3006631d42c68ec28187064405b80230412074429540b7816e064404d80c302e711f46ca40c3816e064404d847b00ae3bccb3b8f10816f064410580c3041202da061c1910416015c0d685a1041a05c4a4c87950876525c0b9824503d6079c40d80c3080e11f4af98dee841b2dcc0d9420b832206b4105820d1d4e017c02b847b2206428c109c12f22110836a4c81970e260824106949904125a848cf9472841b00ec08481d5040e5a0a105c27f1e7108260198a80840b085c94b4191832243220fbd3e1017506460fb81ad0fde09fc01181ad040a064404d82090a1e0834625821302ca085cabe81830416054c531813b1d1d085e41d96090d21084e04d82092072219447e420d8412060c94b815314c9082e6d380b11c79082625885cb1c9d064601181ad03ee547c0c8420784c25caa102d0cd01363bfc0d682052a8205bc24d85a10a1e50846da878d2786027cbd142058322008a101c6f111ee002cb7441b19f6a3a3a0d6c1ad036241b20ffc00122a506c60d881ad297a06c40d681fd83c211ecb3b90fe836343240d6c1b1035a419a0fcc79f01d907d62958ede835b008c28081f5094606b20ebc10f28823bb20d8c1f9013607d401181d71e1a11f40d8852a83af015c0fd96771dea075c29541fb88f643ba0fcc1f50046140422884a32e02540a0fac1f520b103662f580d908d907d60fa90c283ef026c77f41f581363bfc01184510962140431d827f055221ac0058e3483e7015c736402989460a2c02b904d0b0a1404af0950918ea458c1ea8f3f0052407408483252f0d06b6a8181ad117107a625881d883c3015c84f41df80b251c4b99971325a907762c68fc083b300ac4bb41d78b0a42620eac0571d0107462c68e50839b) (ReplayFast.packedGroup 6 0x9bc0b840f380aa03ccb1987d126ae168c5af84d909f22c02079ce8f01e6006402a87d101d205a400b82cb0baa09f489a916d02a105a600b822905523c220a8c2e1082240e414e893909b213e45de40f3803201543e880e90d9e510407990c900aa0a2c019877118b103a636980170da1015602a905881c720cc11c882a815f005c0e640558032015405780e9013502be747827d0032015405780e301d31b0c86640e3a26a20ac41b88331216491c0a890c8815f1af4866405580aa024e04d8017043d015674780552196305477f4055802e432414583c509f25de44104019812603a400b801900aa4d5c0578fb52c2e3f5c7ef8e5b201632f476740af81d2463c0498e5b003203a402a935701261f44057899720063b3c2539509078a3cd2057cff7012703a400b801900aa4d5c0578fb50596024c8378ee303fe39c2049d61701263c5471781871db5024eb0b80931d4a038c82140af81d24ff400c80af02d203a402a9357002e071c16581e3012638ba0f1c01901d2005c02a935702d202bc0e381e303fe3b9443088b9155d078e05780e9002e006402a935702d20b2c0e3827d182a0aac0528bbf08220a7476d41c7a6ae3c5475284a7007606f4103810921e6555c7b640af82d2014c074801900aa0d6400b87d1015e12642ce85090eba125c322833f09da00ec97981590ab102be00c80af01d201549ab8017038e127467d82cb0452136427c8be6838f03a400c805526ae02bc74781ff1dfd02be05780e882d305a47f6805702d23fda0c3c4110149038e20882a901c505a60748017003201540b4935700ae0b2c56a82a905563bea0b4c0e9003201549ab8eff01d2463c00c8055002e05a47378e7f1d323a1c256894504c2175441e890b21ce5a420b4d18f26ae07fc0e340e9803203a47da87d12a361e9447c8b2481eb394c07a40e981d240240748fdf01d2396c49e8169030e3b3a0ccc0571d95061e02b847b1fda34a40ce40e981d241b407481691d465d2449e8f1300ae427ca2081ff220903a60cc8e7102d2015c14581990032078c074818683c7051c0b441878fa233fc76f9357055e413c0c3961320a906660b481992d4259dc0b49683033324f40b481992cee0a820ccc16908f624f415340e99a0a03a4771417182921dc496982ef1062121cbad41699fee05a47da817109b213e4581417182d23ed41e24169a19205a482c893d1dfd05a674781e300321f4414580790eda1dc40b4819920b63d040b893f31066491c41182a90b9644a417084b106ee10243f1905d07b6167499c8c8c83331dbc145838700be44d4419882b2466491c4118837055218ec9ea8199225209c4aaf8223048e002c42d8087111608ea0b4c0790eda078c82c8169051644d4419924710460aa489482e106ee102491241e39d1e006481c877300f1058e28093d311ee5bea055d0b1209100660558019231e3ed4a8d90f50f4a441cac98b24825f015c779410780ae412a00cc0190b3e02ac01b812f194e014c1ac8255003202ac097805306b2329c2cf803724d251dc034810704625b3492c87bf22ed04be0b180ab1f6a00640f184d900ae2c0c84c97b3209502ae00c80ab025e07ae753801726ae3c5c80681ff221104be09781630156193c49f8019032e084cac4412f803202ac0b1864f127e04bc10981eb043b5a0c73841eb825e02ac00b816303d60062109c05306b2167c13d41eb80a60d642cf864f127e4d5c934846909e613b413981eb189e3b8a0f5c1ff037b41bc23d9100825f058c02b8e8102c602ac00c8057002e4d5c09781ff06463b7a097d66b20a902ae05590090156058c00c8e5b26ae3b3c0978a73201504be0cb8689054502ae0b18019015604bc6a7906d220e07842cf805306b243c4284847b29ca43fca39846b09e613b4109412f82c600649ab81eb0032058c055812f1ce23a7428494e503aa014c1ac8c8308f63a84a39846b09e617bc781912f13a504be0b18019015604bc0de93571dc5084e2f785e9043906f62539357046d04be145935708f644d44199233025e142410994e5028e014c2cf935719463c44a39944108d613cc78a85ef0379087692c824f17a654fa109c0572546172c191412f83f6020ca208f0d025e43ca055c163003202ac6a7910720da3a8c2cf821308760784029847b08d211ac10e90fe8427410402b93572e9217fc84f8f13197a0a1a055c16300324d5c05581eb9d4e41c402b805f08f60ad485182131e2d02ae00c859f02c607ac21d80ab1ce20754641847b1d4251cc934821d89e613b42f785e9057102ae21d80190b3e058c9ab82a10156014c2cf843b2d2a4d5c682926908d208742f884ed0f0648da055c2a1051644d4419882b248e242c41b82b528e6510493484f309da17bc2f482b9060230d465180ab1abd0ae6b4a8768856b11ec153c1471e210a8602b81471de507ae00c859f0a360a8426c8163093e07ac0298359054e39c4b4187b10a2a064c97894d728c653942be876309e649a478185ef0bd24964897834d049e1be43a1871b06e90a9e9ab92cb043a0a2c2289135106620ac418882d2466457c45c82f31eda410c0a484cd0a6107ae02b902b1d02497496586372cd607aa151cfdf08f60672150d41100310a1e93491050bd643fa0f5d25d0c6e41ba0b1c163231e058c00c81eb2a3650447da90e92072))))) (q (q (q (ReplayFast.packedGroup 6 0x43608681511e9629cc7594151a8b6051e4158837263a3b8a086cd8f14e6379a055cf91153e01e402b80e9015605247a58f4d1d66368c31d8285094e00ac240892d1e92042615280ac8157015c0748a9f00f202aa074d69b031e490482a40ab82ae10dc14780ab01d23d2c7a68eb31b4618ec14280ad094e00ac47d40e984b617fc14781031dda129c0744103a8b620ac41b8833104602b4152897f1b1e379ca4d82852e6103a6a2d882b106e00c48438de91dda0a143138c6d16ae0acc5a340ab820602ac07484a71dc503a6a2d882d117220ac01880e90902189ca8187b481d34204313863b050a42144c392cb1112140483e40ab9bd20286240908280f3146c05580790bf6028203cc4a502ae01e407980e90292040eb548da281d303a404940f3851e4e5436285d504b65e7a074d45b105a22e4557882b106e18fc25280d11bd61b1c3c99509132a0fbc5ce40d1a63a02be2408ee88157005c02b8de91f363d3482a843728b65a6c4158eed106e31b4152848121061b1410740a19b664ac441688b9155e12047ce8f97013b1e4c9ca40939d6656046d1407980ae0a3c11781030d8e0434b33831d2c9219a44a54067802e41ba032c325053a58dc0ae806516d61b8cb1a837d0f320f7a032c325136101560268711031a0192028d6f7056224044398698808f1f4435e8006805349742439162803300a400b8051003100a600c893d00cd006602380190052064200cc0291fbe00648c7802900aa396a00cc04700ae00a400c86cd0d1201e423d804680f306747f9405580aa019e0148fde80ab0154014806708f600640748ecd0126005c03c8c9920023fe479984b304524d74a2d86032daa20ca049c0331ffe18ec142916680cf00a4803405580aa00a4ac3405580523ff47668fd705024e8c89a90011066005c91993a71ffd011e7fb802980522504014819503f2011c82c4029808e00a47da80550126015cb3b80671cd9024e0148fb5008e39bc77081cd008e3b840148fb51cde015400b9441015641b202ac055008e00a47da8e7080ab00a400c80e90b42015413486cc80ab0154023801720da01a677184a7046d01560148fb5008e39bc77081cd008e3b8400c8047002e41b40148fb51cde03a42e584b125964172023c0470052015403496771f6a0752034c02900aa011c7da968280ab011c0d88028808f011c04d801700a3013401d84db00d1011e019845100be014402a8047012659dc02b8efb094a02944308b7f04fa18fca7782ab10de22e44828695106620ac16f955f29e21f7441188890dae11d4a214093808e313c028407589460892023c051012659dc2ff82a904fa015c019805f00ea20cc4159247106e0b7c170955f2926526c1f48049008e091c42d8d231a3e2202049c055015e014203cc4990f2216840dc829d2c2e53fc2688bcb0f9e1434285962f10321cb4a85405580a2015c00b8055189e51041508ef880ab014400b803300aa510454081e080ab00cc00b847b0d120154540828680ab051c85b40518052014402a801900f2020eb3b832280ab014401480552cee006403cc6cd04d603a202ac05100523ed460a809c80a3005c03c944104fa01447838f0522564f52028c029002e006403c944101d21684028949908761e5402a40519f6a014481c90c9014244d203cceff2032422a033cedf094e172c0ff906d002e415202ac05308d249a41669573185e246c55f404f85162082014c0290f5e00a48c7804f2cee00640dc8029009e03a4366815500f1013e027810700524ff40278083064600a4a8d8055009e019c02b818b1d7e44dc7a9902b0086133442788392a1d019e01b816700f609e408480670086129c036823f2a9d023e02b904c80ab07e4027402980aa0654047804f03e6013c02a808f00524d5ca7e963302fd00a69ab801720da00a463c82ae805300a402b904e811f015400c81b90126013c0418055003206e4047809384da024a047c04f2d4201540ca804f0032015c02a809b002e4d5c44f80d12c661b0c7a98057099a542404785912169034602a804f2c664d5c23d805701a242ba006c4a72a06140400688b680ab015473880551dc603cc02a825e821b015c79f955720ad03ce02a8ee300aa005c027814720d9015602a8e9d01e6015408640f381e600cc027805700aa005ca208ef5150242a2086c24521e503ce02a81fb009d015602780552d0603beb3b81d481b70754a20968280ab0154b3b801900aa036c3618017009e015c1e2845100be03bc75a8efb0292129427e40ef802e015c25380ef02921334a8489590b2207ac85a40ef982a3d6206dc0552cee013c15081e080ab013c02a8017189e02be23d8c15220101560278c4f009e11ec0198a8121fd014613f8fd916b5013e02a93fd20b2430c02a951b015e006406d87d10d9e510402a90390f4a1dd4130804f09f24c02027c0190372465c08481672552436c00d8051009e2d9c745810d24e210543bd85a281b7433486190c9015e0154b3b951b031603bcb3b951b20721de422881632ba902be02a801901d21b34b528155037201e60298359006e17cc234806700d244bc01b90ab00f6123429694e523d9015602a80f320b639bc03c935720ba02bc00b80db20c502beb198f4120c20a2c0a8407981e639bc77080af01e63b84737905b00aa41843b8807882a3) (q (ReplayFast.packedGroup 6 0x242053c145014e045a068c83701a1042602b8dee8207068c6dc40ff802e3842079c9991b6204fc6d040e9906e36fc70d80d18306034403c40d98b2636e2069ca731b29034634594928187034cbb096df125502bea7892b52f9102460cd8091003606a428a87e72ee2303437781d2815b20ac463807680530a3401440a78ee21fb2049c585094620ac46381ca80ef128c2c285012a79017602e904480b716443b8805a803b378400e852700ee024c00e40a1894a13aa049d7bf0142024a03fc4a500fd02861f597c501420f547c1930300b21de409c963d0fda3e52050c4a50b26552445c88bd243a2164981815b169e407479b893102fa44f2049c3eb094a024c75e84eb1dad024e02282b7094a526c41b88b700ff55247c8407780ee378203cc5012d8501de03b807920dd01de54f801d0a4e015c03b906f00fe412a00ad28f2896029c00a853d07025d9a03fc3eb1f22593c35f85eb00fe1454303938f091e3034356407f8522030c089864f0a36341c80f877905060bf43d28b3880ef01dc29390691dc601149ff8f9080ef01dc6f495330522112203cc01720d901de3d7829100ee01e403f906e80f3015c148803f00f212048284079aa6650ec4c78cc70236446c10c4077a606463c14880572a6a01dc03f907f1f3653f431d850102c2409c7d28283129e232203bc39b2a660282033c6bf0bd615dc359401d803a2a7c0338e711bc201dc03c9417105a22e4b27963104b6505c41588370126005c14986c51dda321c17c407980ee01e480f814d013b051c958407980ee00ac03c8093002e4e547cd90270eda053437a87588127015c837835f209617ac80f906d24fe20b445c882b106e3b8c64380ac80f3027428d8481060901de01580770b26050c03c84a52c4d01e603b94171062457c419889302860104b278079002e31ac9ca902706261db414083b3055a0ddcbe8907e80f3505c418915f0a36127ca4f826300b2409c8438fa520fe1a8cbe885b725e101de015805700ee01e47c882652d36414c9fc901c80f30e6c03b8057045e01e404982932cce496c21e825702160c8498982fe80f300ac24080ae80ef015c03b801706be49fc4199233002e54cca9a8079203901de82a969b1f35019e738801d035a01dc033859301a2368c6c78031094e589a068c067035e146c0bd81ad035e030c9b7406780ce37840d692b1105620dc08680d1012f1b1404b40afa1024fe4811406780ce36cc6d18dd11bd2363c01880171bce0d7c44b80b70f69019e0d68057256220b445c8067203a0f5482a801720a60d7c1e980b720ae4b2c8274067835a027403381ad256220b445c882b106e0d7c83785eb1dc631b4152901f20da02b61e990710eaa02dc834409da56220cc91984812106408c00b908100f31de48d54077803a01dc2528079013a5f7c6d1409d835a164c252802b2c4d025e12d8b6315d231aa03cc05720965a6c7c8407780ae01dc03c8da31ba237746f4945b00b2005c1608831012e379c8af8fa50db101e603b81ad00ae505c418885720de0b048258593245e05f406181c480ef015c03b80792a66377203cc2c1035a015c958882b118e01e425185850396527a03cd53307aa4fdc827407780ae03a47cd401d80f22a7c04e801d00ee35e47148045015a39ec15b949b106e22dcb1840ad80ee015c7368d7918f20c94020828f013e1a440ae92d501aa1d5c35f91f3015a175ca688b0513e901de04e80771bc2050ca0b802b10560d742408837263a03ca03bc09d00ee363c6f484a7002e173c6f34077813a505c415883700ee593c05682a512fd01de0a18eed094e076497d907f02fa225200eca9f00f2027402b8041003a39b402c80771cf6068c73c97811bad01de02b8e6d00b20c9402080770836057406c407781aa35e200eca9f00f2027400e81a3246a5e04a61401d813a050c2c98057003a37746f48059002e0b0404b8de702fa0a1403b883110ae02ba00ec09d0286164c192828f282e20cc418923310ae03fc12d97810eae54642dd801d02060b0435f80972a56364a081d0870c765f7207fc09d282e20c442b814300ae164c240908320a20b04917817d015f5d740e2409d851e02740578e4a813b027407f8db31d7a040c7cd8a731f325e0404941039d7a129c6d9802b002e3e6431d8285090224b40848f9681ff0a3c057c4372f62015c28d9149008258dc04f869106fa4b545b39282813b015c04e8db32d36377204ec325051e00ac04e80af01265e043ab8f990b760a140d540af864a0a3c28d963b086e5ec43b0969b0736096c971875723ee3b0204ec02b00ae03a47cd801705823e6414288b1105a22e41e98f9d08721b046c9825b012712047cb40799ce2146c03c81af0bf62a7c05789251b4600ac049835d0902068c7a78f49013a3d2a079cee925c63bba057c0f31e86516c41688b9015e32946c740af81fe3bb400b8103015d03fea2d882d2bf903ce02b80f31e7e3d346d180590582505c04b882d034a22e4a818f4681e7146c0d785fb00ae0a3c018906f002e0b040798ddd01fe48bc18581a508620c746f288992c3103cea2d882d117220c442b882f105200c42c98057227a03f40be922f012e414c021828509020f4c03190512fb6415a055d68b01e501e67388a9f00f2015c14780ab021a3e440ab969b20a63cfc142814914ed) (ReplayFast.packedGroup 6 0x35fc04bc45f006611ecb4794c31b72315c6ca82fd21460a144244067812a019c02ec05d00ee35fa04ad6592d1d016e04080290252059c00e8a9f012a236cb4794c308ce36e470580330286164ca0a805b105a385445c82fd29e2497a04ac017052e236cb4784671b72382c01986c50b26050ca0a80e1018220bcb9d8da9114a16ec22e84c927164fc49004093852e04343c986c710be5cea040c0292a360202048c4512986497c06f81b71c1502060148129003a033c055968e805300a40949811003a46d404080910252059c00e8a9f075a35fc0498db9028251644168d951172129c233847b00ae5eec4c1842c812711ec1318e0e81030eb400e8167025202440148db9010203c492f81a3298502060788d7f1b72497c24c85c3010211ec0e78151025a383a040c141027a35c203bd4c301a6384a02ece11007b040c92f402982ce382c00e845102ce04a40488057005200f454f8db9075a46d407f80571b2a129c23d84670c760a0c3858983246900f600b84192a6649041ea8df7034a18ecb2e94071be500a601480910252059c00e8a9f00ba36e403b803d00ea02047138ddb18ce318c70f80a71b390206aa488b701021eac068903c8103024c06880a11c3900f600e925f00ee2a7c00e8167012200a46dc803d075a02542668081298502560508dac807b1454a0d938f034e3274a0d815b013e00f437491810185024e0508d9a8103164c0574077953e00740b38129012200a46dc805d05325704079807701021d4c4ac8e1e8103025c23d8d9901d236ac97481c280ef00748da801d24be00a424e801d02ce04a40488a9f053257040799235075a36a4266807708ce136470a94d70b9901de55792b51d59017602b841900ee01740408df9014237da040c0770b26114402c963d2fde020471387531c3e18ec3bc84a309110206498817d08a21294a5f84e30c7e028499f8e1c80bb01dc02b8299093a57049d780950102004c02e8df91b4a37ccae892e880bb5994498943b2c7e34840cf812100ba058c24b407788a2370c1ea80590c7e58f46de854f11aa01da014c1671c1602440948167003a2a7c02b817f002e00a46dc8093188a35dc6c68dd3208218ec25382850e162e8c4d440939b7235fc0a28593002e51b4418915f1c220a1403ec7792c8e0c62014c057058200a46d88d771ba651b402c80932fca40f2014c14d11b605142c982c1002e127c02b946d106620c4919915f02d611ec03e8029050a02dc1318df282d7005c02b81a50a8e48bc31a8df705021de4b238658829b0b046b9816d029a05aa0bfc17f075a00740b380f181e235fa0bfc0910252059c0c3817f1b62376c0d1904082ff00740948167010a02446dc817f034633f20c3c1b3010a02440948167003a11446dc8145030e062c4608d832f8e1db423d93951b09062e0b38e13003a51b441595d12139061ebf991b482ff05142c98d871c4e51b4146877910620c648af964682db0f54033c067246900a64b080291b0901f603e82631c4105ae6b983d51b7a024ca2c40e18066054492f40918252059c00e809101c205ac8c482d482d7033c287815926a205a6b4781871c29038604881293022007409480e102ce08f46bf40e1812204a400e8a9f29860384181968e81c3167428492af0932142493b88f5259248d2048c0910a4e04a2048c01d02520244067d4c3047a236a048d18f0252059c00e847b012203846c286c5019e3624221930e81c30eb400e816708de0244070801702d600740b3809102fd0386019801708a25a6c0b680e11ba64c946fc4091803a059c09483ad012205a20c3c6c5019d05fe00b817f24bd0246a6a809082ff00cc22893251c1905ae70c8cbd1b2d05a646d801701e3384c65e8d94812b12743ae81a5182e1f9c9d0809481af1264287815f01ae196a03dc03d02b6465403d848d01e1058e3538cc68203126c0b78f5b2766167428492770c3a058c174405d82d21b1421f83610202169c4d6805c82d31b14aed416788fa0072033c2c100b2019c9174163893615cc324816f276616747ad82eb0c3a13b41f2401d9fbe00746f0415da33e11a20abcd7b14e636420a8cdb906ba3852010cd2d01150076010801d3022419a010c05720960084a9980570042005c836904b02a200740108e7120ce48d42f58ee30056129c022863b050a22c4496882b105a0a9441b88b9252a055c0be929701be3e447188f4282af129c3aa8f912f7641c20a8c05720963b8c00e80211ce2419c00b8a9f20da593c0a882850d7e00ac93f882b106e31b4152825320d2213417e907082a31afc015976323e617ac284859d24ee5cb417684a718da4a54152817d25320f04814864b09da1d0204ed5991ccd008600e8021246a041c8379067013a5fcc36280cf025a41c20a3c5df09da52fa04ec09d20da068c7c8409dad36527a010c01d004241bcb278ee3013a39c40a3965920cd02767388ba51f22050404e4021a46a2a7c00e906f20ce0544362815702ba04b4010415d8d8a585c149825b18d64e548f297a11855055e362816b02ae00840b586c509321424afb936709a6096c96485d52fd9055e36285a118d2110cb4a41519dc639c40a3ca7320d904b63c89394822f1b242cd9191065d04363e791930f260f72085c1d11d3d01be03782ce803b00747ef4007825a001a048d625057a))) (q (ReplayFast.packedGroup 6 0x115435440f581e603c41ea809b2a820c8c02b82b120561a649f6886c81e703c407995870936142424b801d00a6550401b820728e649a42d9864d0dc215d407a84e70a8a05d40ae40f58b3615ac367900d0896578c60c40f3804a03c600e82331dc6041c7ef827f1f22007407180e98bba49a2071c4a505620494486890b10e620fc45d82e1036a4f2a070c01d03aa59dc10e409d803a02740708037083d038604e828f003a00ec04a808903aa014c1ac821d040e51cc93484ed09e617bc2f4878901c204541a68177064a10941f040e184b24e5c21896490c2a5e746c940df86860d1c176811b2646086204ed8111d4a00749cb80df00a60d64169809501120874a39926909e617bc1d68e2f05060adc06c88f7013a5bd4753876d022d037ec0881d481b320dc8b497312935035602982d30ab600ec12c924d259a53ea04ac01d00325ac404a40d386865632068c46f2131033e2768783086a206440b856d289e48ba03cc0571fe218ec03c40c3827220ea057c1652d31025602b8094815b163484d40a785965b9204ac01d1f6a3a0203fc4a52d7653c203bc1831e4a5402014c97b1d390076014801d1bc101a61548203228900f64b98ec280570a24061401da46a00f403b80690052007401582d30c9e01fc02380df0052007401590710b16009a03fc0a700ef00a402b904b04c600a403494fd00fe17fc00e8057005600fcaa0928700ee3e44057901e80ff17fc0148057015a00fc0148069003a0b4c0ef4069807a1fbc014906700fe129c022806900520074015802719760254977407f80d201fa053c5ff0052007402b802b05a6394c03f8045094e526c41c883d014e41ba03fc0291dc501a60348059249201fa061d211028a214203fc02900ee419c252806929aa17fc014801d00ae00ac03f88b91176029e90e88671216029a057d6f110de21b490e886711a6029e8a296fb0e0a1aa40539690815b413482a87af00521e9c03f88b911764874433890b094a015c0158029003a538c15596fb27925a443bb80a783de02b2034c029020d00f60148107005239c40158029003a01a401e8029014d02b646f94f4814f098c837402b80ae029c0158dee814f527c015c02b00523782048c11d0121025e1558f14805700a4836918f0055020610b9068805700a400e82d3010200ac73c831b1dd60aa4297927e805700a400e82d30102005c1658e5312a600ac07a863f012e029c7148e75008a54a43d68e7d0d860352053c4a510c207fc45a88b9120a3b9c25b85531189025e014801d0102005c01582d301ea18fc2528e530596117c04b8e29008a526c65c9529107a20dc92388b701aa31e42ff85d50d862b4c73e85c72bea238c73988ed09321424a7b824d05c61f5c56c4097894a254c13e88b5156213fc3308673092d00ae1698e531dda39ec022949b0056255a040c029010241b2048c4a5192d020600b8029007a41ba03bc02920dd00f6014801d094a331c73885dd00562dfa014d68f00520b4c0488077007a011c056809708fa029c06f405d8bd64bd4a4384f6807b46d402e803d012200a40568097094e11f4040827f249236e402195410e42103c6ea4081812217ac02e803d00520b4c04b808500ee550424d816f1eb64ecc08083850c3a0cf40dc920b284d00f605680af005346d4014805d2a8200f202ec47d1c1601740568097010211f43818db880bb5a3c0408091025200a402e8295011200fc8da86bf04b65dcc2f5913f05fa18b431895530bae1d22040c47d1c1611ec0488097010202b425391b5085a4924021852b25de543c04ac51d100d017602e8097018602b4253847d019e3604019809518e9033e04b84a708fa236cb008db880bb11f402e8108818702b404080af812e082446d409188fa0244709409780ee11f404b809108fa04a401480af00ae497c14a8a9f018611246c840c38252024492f953302e502be01e91b48143164c2c68f18812302843f78090814f218c2954091814e01dc23e86890121029e05087ef014e02bc056847d018612946dc8e0b27d65522061c0a705a601dc04d80ad08fa028425286891b16365caa492111172363490e801102c20aacb7d82cb0a4229e2060c27f177902be05380af0142055475883770326145415880ad04ba02de4339128815f01dc05382d3041502b603b94bc814f00a405083eb0251028646d8077014e0b4c04d847d0142129401980ad051618dca6f8c75106620ac923890b106e1c9c6ca82b101c64f2c17081bb187902b603b80a705a6026c23e8c151b35029e02b847d014201dc094803d1bee0f540d181568143020423e8d7f182a01dc04bc2d303cd01de03b847d021101de8c78076812b03647054077802e11f470988db007a11f403b8c151b2901de2528033007a317c6634067802e43ca02dc017214100f604080290252059c00e8a9f00b601746bf8067007a025c03b403d80ce530c01e809384c65a3a033c01702d210e40b2809280bb059c6bf8a9f003a059c09480290102016c02e8067012e0242033c01d02ce04a4014808100b601740338e0b003a016c0b3946d015a3832033c4511b7637046de898d0a0211ec64a8cc71b7e17ac6e1405d80ba236c0198db901be382c4b78d9480bb1694b478169198e1b1421c87930c2e5cea02dc081005204a40b3801d153e016c04a805d00ce) (q (ReplayFast.packedGroup 6 0x20c003801d127a00346274007803a00f4003800d1dc6010c03a8107288241ba021c007007a0034771809500ae08bc00e804d05a600640448043020e01ac7a1906f00ee20b445c92bb2f7101de00e803b051608b4ab2901f03ba419a035c01d009a015c1178095020e00ec169801901120a2c91e813b106620c44169233248e215c45c950120d241ac83796ab00ee12dc37d848520e252fc66394f30be619543dd84f3069a1844b66824300d6407c1b980ce80ef160c2cb90710f76344203ac091020d010e0838007001a00f40488ee2807b003400e8ee300574e5c7ef400d800e129c2e5800c804f00741ea96771f7d003600e800d004e59dcac380271fbd007e7b590f7003e25a2013c00d2d620072008c1af010100360cb8007001a041c0138057047a0f542539135105a22e4bdd8833003a0964848883110ae208caea80ad2486060c9a780110d92010c15293750c7a03e41d681410389009e14280068023080406c882a801b001c0fc810700ae0a1489a823d07aa129c41688b92f7620c48af8033003a09642ad8d25248634a431d892d0d9259ac15287550c7a17b41d68141001a03443d3807c801b1b247d483e5034e0684b0d91912dc5001e00e803d000e01fc06d8019001a01dc03c802708be51040878075059600ac31d827f013a0284a8094e111724874b7d87050022075c78e84510a9d004613f863b1172219c13a921d2df622ec48592470556004435496f10e4e03dc28085050a06083204ecebd1d8a1144441402b803a3b9c7638f211e32114405094f1005609fc15588b9207a325490e829b02c21ff2013c02700f301dc006801d01b600f403f8007072603fc03c9441021e3b247688ed5029e540203cc00d01b60074003826100fe3a0c0cc402780fe003400e8027127a04ba03bc09d00fd003600e800701b6006401e807700f200340718c2901c6007406494410245038e00e83d528823f245dc8fce801b0034b5a852a8193015c38390a4801b007400c80c9001a3eea064c01d00323ef203cc07700fe09fc154852b01b2160c47b96fb0eda126c0784077894e00f406d801d0032001c2ff80f300ae01dc07284b7116e038c0738079279a032203cc4a7007a036c079801d003201dc07284b7116e015c03c8fee81c7129c00e801901ca12dc45b883701ea129c00e801901ca12dc45d890b00ae3fc415b80e90a0d01de0798057007a036c00e807f006e001caa08fd700ee039c2c6818327fe540400588b9117a487443388590202081c07c81c901c60712080c03d01b6001c7fa80472b324032073c0e71fe101de06d80f3007a01dc80240ff803a00641ea810f1d7503d60c18f2281e7007406d810881e3143c67a40db80fe03c406d807e81c70e341d1945c80ff39c400e80072cee5a82003c01d000e24f423d8f1101ea00f4003807f08f603cc071858d0a56401a07ac00700fe03cc08140e381e6007400c893d01c611ec80b8f1f02663c7c80b9541207a0a2407a40e3803a006423d8fcc81971b6c5e8407fad06001a013c01d05a600641ea8057013a023c015901d0536058458e4007807a007403f82d3003202247388057013a032c013822f000e198c3664027803a0b4c00c8027013b547c00e40278196009a04ac01d05a6040203fce7101e65622015c593005500f604e8095022e047404d801d007a03fc0718593021a014ca20846b0bba1c0c03f8f14821b015c3818ef281c700f407f809d012a045c08e809b003a0344029944108d6177478690f304fe038a07fc03d013a025408b811d01365bfc0cb8ecf003a014c23585dd0bfe0674a7888bb12160adc283403d813a025408b811d0136007400c83d52882043401e8ec307aa0074029846b0bba510425384b71176242c0928fc2807b0f5401e80ff1f85047600e80190112419c936811d0242015c11792c100ae007473694411cf6331c25294f10bba5aea094c01d1c96043c1ea4121a0ce047400e8e55021e065a08ec01d003249b40908129023a014c23585dd0a5601fc0eb4129803a59dc0f94121803a006493680571fb6014ca20846b1fd21774a7888bb121606fa08bc09d022e026c08181210b26561c2958c4e824302540fd81168207007400c8102823b015c0fa4117803a00ec02b8117124603b208bc095013a3f7c833801d003249b4013410d803a042600c8f7a820300647c8409d813a03ce06d80f1803a0a449818259006e3514110806d228e5b4c30440e1ada62e9206dc01d05224c0c01b95210441027602b801d043a5d647404095812a027407080db2a8203c404d801d01e604bca208c4e81e703c400e810102120434a20827f01e5043602b827f01ea40aa084c01d07aa5104081c47b1f7d0406078801d032e5104ac340f1893600740bc801d01e24ec477140f1803a126c2b980f128823f7c13f8f9101e703d418a40f180ae007401b83d5294240747ed840f01ea3b7c59790ab1c76015434e8af881c3604406dc09d1ce2036c00e409d812a027407080f120de026caa080f302023f0c78a849b0a12125c00e81bd24d2410c2f4840f0a564c1432685830e5205f43dc410181e241bc04d80f300ae55041ea903504fe3bec07ac2a90d32036443640f3a01603c600e954101e2026c07980f501fe3b0c93485dd012e3b6c28396872de103fe00e80e9024a24144868867107e) (ReplayFast.packedGroup 6 0x15c088804d004e193c49f850909da16d402a805b122e4d9c9cd813902ee48bca2c866d04fa0a945b7405b800e005c00a8027004a0154394801f003a00a40158033009a00347b6827d29de04ec4198831248e215c37d910880ab001c327893f003e005400b80570222004466385e9297e13b402a85b48057001c00b801520dd00a600a801f000e005c00e8025021e3a92012c01500b5007e00a807c801b001c00a8017201600540068007002e025200ac01f004a01bc0488014804b009400e8015272e00ac00f80290066129442e900280df009400e8015272e006400f84a507aa01bc019885d01a101be00f801d002a4e5c00c83d500ae009403884a5011e4a44af04025803e00540398091002a0074039801f00560094037804d06b200a4019858d000e4e5c252864f127e40343c880d71e6a04ecb1340738056009400f807301ba5402039c057003a25d400a402580e6007c00a809100e6007c01580570052001c00880a5082e103c9218025205501ce00f802b00ae00a400e8015272e0044003864f127e40147f68ce70a12331ca5f85e909da16d403980c500aa4032039c13902764d9c79a4055803a004413080070d861cfc5b1402b803a00549cb801907aa007c0488f7a8053005400f8107012200740158014804b1e444744015803a0054008805500510056012801480ab59dc00f80570022003400380171d96029405384170d863bf2014c015013a0096008801d2eb20034975401f8022001c00e801f272e00640398075005200dc24e8b2f2156043c9d895ed00aa0f54b5a85a5004a02f457b86c30cd9009600e9397021e0092014c073003a007c9cb801900521294040407580e6007400f93970032001c094822b00ea00dc24e8b2f2156043c9d895ed00aa16947ef805715ee103c80e407580e6007c00e9397003204a42528e551ce6552402b88bb1cda242c64b4073803a007c0399645003a007c9cb8019094a01d40858081810212dc45d890b192e0752040c01d0e62007a03ac075000e126400f84a50022193c49f801d0eba020c02b80ad03aa51cc0a38cc709da1774b48890d0076098443996f10102399a041c731003901ce03980750106007400f9397094a00440038e5500ae39b4a398cc70bba5a44486803b040e21cc8bc89090111020e03a80070932007400f939700321294008864f127e005c119875d18f2395402b8e6d28e6051c66384ed0bba5a4401d8261121a21cc0448081853a53a203ac01d003e4e5c00c83d5021e394200fc00d003e030c4b984a5003a0284767805729e201d4779401f801a001c00e80c3003e0284040803725a23b3c76d8f0f096a540200fc01d018e014c23585dd000e030c05080830a121264252800d002e020401b92d1092e18d404b801f1db5031e02b800d1de5030e006801d0142006476140a1800e003400e946b1c5d007eb4496f08023007c0084095917e007203ec00d01d6001a00fc01f00fa015c04a80a080fb01f4050801d2c8a5a0a056d66518f9028603e800d189d027600e8019001a3b0a03ec015003e01f402b8095812203b2044d6f11cc5007e00f9588810700347674073a31e001a00fc073003d02060068e2e80e700740069397189d007e040801c802b3b8c006c007003a005402b800d002e59dc8504015801a004600380170379003600a81ff003a00440068190802b001c8c7801d01de004600a8011004e015c253801d003e01cc07681fb2a9201d645d8cad24d101ce008847b001a401a00fc01d0076001c00f8ea1053e557200fc47b0023004400ac00d03fe5622008c011004e01cc738800d000e00744b28fdf08ae407a008c0111ce2007401d955c8023001c14f8e70801b007401d800704b20a4c00685d5272a31ac36288cf26ea483c940973b0925003600680070526007412c802700ae005c00880ed00a64dd400a952712e1004623d8010802b03e46ad81af003a00ec0038017003e037ca938d3302290046013800d0022020c2538075056e0052041c1af000e193c49f801d028605042148d0b00ca408203ac02700e758c48334015917222dc416883722d601ca008d06b000e126400e8027094e005403a84b7059e51fc008907100a61e44876846126e901d645b88372e123c8a00ac02700ae129c003801d2096014c03a85d90ba2005425b82cf002241c40ae90ec802b00340038293003a0964013864f127e22e445b882d106e48f465982b71e461a940be818305023d1c00a8f3680eb001c149801d04b2005cacf97e3023607945d8400d804e00340418007052617543629423272a007412c940f0b5e31acab8946b035e00ec014808903aa081c03a8b63019a031c061943116f9022600382930d8a4e5400e825918d651ac0d7803b010a005c8f282f701a65e7408a82072d41020e003801d28d63a8423d800c804f0224041847b004d02267c88083803a006404196b1000e007400c801709165a92041c01d00320206b58810680ff16ecba3407d800e463c738406780ce001a03cc007002e49ba03bc007002e1c5a02dc05700b6001a006c00d003901d600e8053000e193c49f8039122e4dccb95400d800e51ac7384007803a001c0fe800c80d7014c1ac803b02b6506c04f85151076068411a401582ca0052021c32516f605dc2b8403d83060dea006d06d000f001c00e893d001a)))) (q (q (ReplayFast.packedGroup 6 0x9c02d802f003a00340258017018a506c28a817d271e0ddc04f402fafde0032013c01500b6012c2568017018a027400680850046009c0088033269e0614146801f040a0342015c015004600ac074801e805702141de4027801a0086042807a8027114496c400d802e027406280890026003400dc05f1cb9004e006801b00260214010823d003a42c402d85eb004e007c003802b00fa17cc075402780be009a010c00d003601c42ff8013005e011402f8689018e032400a811301a611cc09d923d14c64524417924925ea17ac41484ed14de018c11385e5047e23bc43b8021003a0a2c1208a6701de175c2dd82110aaa013c534849f24c6133c18b854300fa1dcc53840218bd61afc31685bb174d006e009800d00420044239805b2492006c3d0402180be004400a87ef000e1364010402b851605c2009c013001a01140158037012e025401a8052806f00ac009800d006e08f402b80a7010201cc266828b008e05c40524057896219442e580c2805700ac04440539c6a023a015c02300260034022802b08fe03dc1698045008e38d402280cf019a02b401ec4b104fe4544977872100d214142818411081617042de86dc805700dc009800d007a014c23f802a80a7030c06a81188057149c015403d8e1a004c006801d003e031c02f84732292017417e80f50b46356403e8771014100de0118013001a11cc01e803725ea007c4298014807b017c23f825100de03e405e403783b6019c07e803c8027004c044403581ae08f49a78090802700340098035024e008a01ac035047a007201ac045002a38c40114013801a00d404484730022008c23f801302de016c1ca9465282605f41bb93de802701d41698047006e4ef40099248806f076c02b80fd0306575c9bb965e806b037c008400d80aa0274044800d00a600d401b80c5047a005411e82d3153e01c491e813b105620c441b915f018e007c003805b2d4a4d749dd913922ba1afc13385bb00fa0a940be863323e618f439f8ae902f6232c4fa4035801a014c01a8037803a406402d4035801a00cc02980c500b65a9411e84ad00961afc13380151c6248f409d8023106620ac9b485092466224c41b817d22723ea4152807d047a005409d863b050a00d406897530ee60ec4189865906ee16ec05f403581b2028c34697b51b25003602980b900220034062808900a600d400c8014806b016c01b801d0196034409e840f006a0a2402584ad08e218ec9908cc3017a20e411f8779243a219c4478659278e0ed42dd9272806b007406580d1027a00dc13080d1051200d415493211072210443388a3278a003c0f6801f099a07dc48c40cb803a0a6c01b804b095a09fc99080f300d220e411f85bb10ce08640f693c6801b0314008954101a2003400e805b0512200205cc0cb0021014e05c80550032014c01d923a81f34f3497440d58c7611442df89191152228491992b927aa020205cc0b900aa51040628075011202742df823d174e005205cc0ff00aa146ca20803b00a6096406a8015018a136403a8089013a004409f85bf006a133414889192566229c07c86db108a0344ba580b90ef20a0c2d88f2917b1035606a801081ff007cc08801081ef38d405e40a189b2001c60f4073814211fc03940d580a60d6414882592d3a0352075c6bd0f7603ac95540f58dca5d42079c27f2a9d03c600986bf04b603bc31885bb2672196410a8773051e0342077c62d0c5e4dfc35e933881db143c24b88f506cd03ae90586b281d30aa40c184b10a0202349768838813f0aa49ee9128808705dc37e8325051e5b1c26a8d4b2a2604140214039813e057c01c831f21c2077206cc131026e13a41e140b78d120b2c06c8ace809318dc15884b3081e0a2436586992ad621bc43681830302487441b88d30cae5af49d491532e4e24cc2de80492b2e23c42f14021822603745354005816e20e2000c4b3056e2eec142800500020082073c16101a101ae653806a81cb005c02340e380521a2406f82d30562463c16586cd15a9037e24d917f0039001e00384f881bb001c0a940db800e070206cc0070451035e0038d6a81a7001cb8340d1800e40e2067c0071a8503360038d3e8193001c69c40c7800e34f2062c0072191030e0038ff8817b001c86840ad800e435a053c007219d029600390de8143001c82e409d800e416204bc0071ec102560038f5e8123001c795408f800e3cca044c0071eb9020e00390ca8103001c7fd407d800e433203cc0071a6d01de0038d3a80eb001c8634073800e4362037c0071f65019e003908c80b7001c8454057800e425a02ac0071bf900ae0038e948053001c77f40278b3a14240ac951d0326571a012c0072186001c7d68fa30021007e00390c2803b001c7fb4015800e3eb2008c0071d1d00360038e8f1f6a3eb2003c029002a001c00b802700560154a36882d11720034a8190fa801b004400e801f009a00940068917198e17bca5f8015000e005c02b81110c9e24fc279939b27d248bc1fe97d0801b00a40158027001a005403c8007002e01547b684cd072d0156006801500cd003600a8007002e015c00f8111003a0134008864f127e009466385ef001a245cb5b400d801a009c00a8077005200ac0198007002e3db487d813b0946589a006c011004a007400f8cc70bde17a4a5f8029005600540038017001a) (q (ReplayFast.packedGroup 5 0x596a019c03b0526007c0a4806d0b32451c342402f9082219c9df80b4804f00a40418027005e00cc0628035002a60440d14035b02200e40084033805e009c0199397093245fc00880352cb2397201ac01500aa03441408141281620cc4498e5d052631ac2ea9395062632bc3b696af00f900be0139397010600dc00a97c500b600bc06281a3260645fc1488931091a058400a80d1023e0a0c9c78034805f009c01783e7002100be0138037002a007c9cb8143005e3974bc0968b09b2001c08980dd166100be0139397006e0a4c04197c500b60164068828100aa007c00a94171066208c017803500820694b0f86a306ee07b45954037806e009c01980c5007308f404e4033804e09949cb8e5c804f009c01940378f5e0042013c027231e004201ac11301ba001c59b4027804e193c019c09b0139009e0138083003a09f404e803329de20cc411944306ee1f9a013c01d004e005404e8033018a020c01184af005e00d4026803700ea2184155827d16fe21bc30582de806f00ec019845100f201dc2ea826104fa53bc419882b105e208c12490ad2886453400781ed03e207bc4b8821b04320224189829d027602ec05980d108c603ea01ac01d013a020c02a803500ea11e4b9a805a806b005401985d504fa53bc419882f104642b4a21914d06ee003c9c880890226037409d973f14d900be011809d0256007a013c09d003a020c013803304fa53bc41988232f7a510a013c09d08a2020c0628027004612bc00c8055003a007c28088b4804f066c013892f2c2e3034ba240278106007400c8055013a00cc0388861055609f4a77886f106620bc41190ad288645341bb800f28223ae4003808901a2036c05a80bb00c20b72006c09d001a009a015cfc11c2243e40f490f0804f005c062400d805600cc0068027003a537c419882b104620dc14585cb055244a49e384b106ee002c0119823010d009e01580272d1a01d2013c02b0192031c01980270bd60bf4924913f00fa22c431d8285106648cc078402b805e00ac169801900aa11fc03a8045001a504403c807705a600d4011402b805e00340088015006e015423f802b00ea00348c4801f004e0fb403e9263232900de013800d010a01ac03d402f802200bc00e4013907e004a013c00d004e50440138017018a027401b8011047a00648da40378046009c02d804b002e031404e807900ee0034b03801d0032015423f8075006b039401e807c804f027402d8027006a00442d68015013a00440198017018a145402584ad0192031c0069451006e007c0a1941526d220cc0be92332eea2d3c5d24037801a4e4494b83ff02fa4da401c8c9a806b) (ReplayFast.packedGroup 4 0xaa428a941b271e05f41bb80050119000e01680fd10ce210400180b5005e0264007827706ee0e4407381348003000400580090112504400a8055018e03240198035263a20e44169417003e12640764001806a027400982d30ab6002404480c704b2000465e80c501a21d3c2e8804300c9004e01a81ff0039002e02a809d006a07fc01a801b0056002c0099002805707fc802401b806a006c015847f197a43dc055903c8057006c00580350056004e259863f00264c72015c47f197a43bc055903a8037006c11e80c4803700d400580010055002e011803503fe002c0be929700120222005c009011202c4042800b075a081413c80c7003a08f4062824b0d8a3972005ccbd0069002600d8015013a48f44158837001a020c259813b01520214005801f09b2001c05b931d056e4e8c02a808b04f2002412c80308017006c00a809d247a20ac41b88331046003404184b3197a0adc31f80d101160234005817d04ee0ddc0574033818a003400080828037006c0548033007200dc00e403983fe00d201bc09d047a0c0c0624033806a00cc00f940328b5006e00d80338066027201ac00d010500ce01980548063516441790ad006213349ae807f017500ce00c8259018e08f406280a9006600ec14982d3153e3514af4814b228e48fc9a382f50f3a))) (q (ReplayFast.packedGroup 3 0xadc31f845100060154a3580c505060a4455c400b80160052001c045011620e48e68002801700240b080050db6146c044809d0226037426c813f099a2cc2004c00501c200240a28014801300243bc83870e010026062800505325702002c035003a0024259800b000a0024010800b003a0064011818900a9002e004815b26be0312004d18f00120344005801d018a00d402880148017002c062815526bd002e00480d1003a006401a96f711ee20dc97080548013002400a800b15b60312004c035003a0ac40068085011204fc004400b810a003400e82cb006a0ac428d829b0112136404e84cd018100260b092e4800b) (q (ReplayFast.packedGroup 2 0xc04e9397012646d2000c001004d000e01480018006007c00280090006000401a8025000e55042ff800b01a2012404e400b803a60440024009818a0014001803f053e557400f4007810a038a001c003000b000400840038006149c00240038016034400a81450012001401a84b30a36022404e84d9000e) (ReplayFast.packedGroup 0 0x1002e0274001809b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37531 : (runProg 6 (evenMask 217) (s37531,get4 s37531 0) p37531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h77 h82 h85 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s37531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3301,(R Z7665 u104 104),(R u1 Z3 1)⟩,⟨(R u82 Z918 82),Z4492,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1592 91),Z5661,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2649,(R Z6858 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3572,(R Z7763 u98 98),(R (R Z297 u69 69) u72 72)⟩,⟨(R u21 Z1103 21),(R (R Z4759 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u36 Z1837 36),(R Z6072 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2802,(R (R Z7002 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z588 u44 44),Z3817,(R (R Z7828 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1254,(R (R Z4869 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u37 Z2278 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),(R Z7146 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z732,Z4115,Z732,Z732⟩,⟨(R u77 Z1483 77),(R Z5161 u56 56),(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R Z2434 u103 103),Z6725,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3187,Z7431,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,(R Z7691 u98 98),(R u65 Z31 65)⟩,⟨Z936,Z4600,Z936,Z936⟩,⟨Z1631,(R Z5847 u56 56),Z1631,Z1631⟩,⟨Z2684,Z6878,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z441 65),Z3632,(R (R Z7780 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1141,(R (R Z4784 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R Z6140 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R Z7018 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u77 Z648 77),Z3860,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u82 Z1347 82),(R (R Z4896 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2339,(R (R Z6574 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u121 Z2982 121),Z7165,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u77 Z763 77),Z4220,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1513,Z5190,Z1513,Z1513⟩,⟨Z2477,Z6753,Z2477,Z2477⟩,⟨Z3206,(R (R Z7454 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3413,(R (R Z7715 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1006,Z4668,Z1006,Z1006⟩,⟨Z1651,Z5982,Z1651,Z1651⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6912,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z488,Z3713,Z7796,Z488⟩,⟨Z1184,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2102 121),Z6308,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2894,(R Z7074 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z685,Z3885,Z685,Z685⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R Z6606 u104 104),Z2374,Z2374⟩,⟨Z3093,(R (R Z7249 u98 98) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z796,Z4296,Z796,Z796⟩,⟨Z1533,Z5431,Z1533,Z1533⟩,⟨Z2558,Z6790,Z2558,Z2558⟩,⟨Z3251,(R (R Z7471 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3512,(R (R Z7745 u98 98) u104 104),(R u36 Z161 36)⟩,⟨(R u82 Z1031 82),Z4732,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u36 Z1773 36),Z6018,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2783,Z6979,Z2783,Z2783⟩⟩,⟨⟨(R u27 Z522 27),Z3763,(R Z7812 u104 104),(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4831 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6462 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z705 77),(R (R Z4024 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R (R Z6650 u44 44) u108 108),Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R Z7267 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4400,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,(R Z5504 u56 56),Z1552,Z1552⟩,⟨Z2616,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2616,Z2616⟩,⟨Z3277,(R Z7646 u98 98),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R (R Z7670 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u82 Z923 82),Z4512,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2656,(R Z6862 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3578,(R Z7768 u98 98),(R (R Z322 u5 5) u8 8)⟩,⟨Z1110,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6080,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩⟩,⟨⟨Z602,Z3823,(R (R Z7832 u44 44) u108 108),Z602⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4876 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6546 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R Z7150 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z749,Z4132,Z749,Z749⟩,⟨Z1501,Z5172,Z1501,Z1501⟩,⟨Z2439,Z6730,Z2439,Z2439⟩,⟨Z3194,Z7438,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R Z7696 u98 98),Z35⟩,⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1636,Z5854,Z1636,Z1636⟩,⟨(R Z2694 u100 100),(R Z6891 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z459,Z3639,Z7784,Z459⟩,⟨(R u21 Z1151 21),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1969 37),Z6154,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,Z7022,Z2847,Z2847⟩⟩,⟨⟨(R u77 Z656 77),Z3864,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u82 Z1353 82),(R (R Z4901 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7193,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z768,Z4244,Z768,Z768⟩,⟨Z1517,Z5282,Z1517,Z1517⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6757 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3210,Z7459,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R (R Z7733 u98 98) u104 104),(R u1 Z100 1)⟩,⟨Z1014,Z4684,Z1014,Z1014⟩,⟨Z1655,Z5993,Z1655,Z1655⟩,⟨(R u101 Z2738 101),Z6935,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3742,(R (R (R Z7800 u44 44) u104 104) u108 108),Z498⟩,⟨(R Z1196 u85 85),(R (R Z4813 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,(R Z6318 u104 104),Z2117,Z2117⟩,⟨Z2903,(R Z7108 u98 98),Z2903,Z2903⟩⟩,⟨⟨Z689,(R (R Z3980 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,(R Z6612 u104 104),Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R Z7253 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),Z4312,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,Z5443,Z1538,Z1538⟩,⟨(R Z2565 u18 18),(R Z6821 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3259,Z7477,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3524,(R (R (R Z7749 u44 44) u98 98) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨Z1035,(R (R Z4738 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R Z1813 u100 100) u103 103),Z6030,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2790,Z6986,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R Z7816 u104 104),(R u91 Z546 91)⟩,⟨Z1234,(R (R Z4840 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2194 u44 44),Z6470,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7133 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z709,(R (R (R Z4036 u8 8) u56 56) u72 72),Z709,Z709⟩,⟨(R u91 Z1425 91),(R Z5123 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,Z6678,Z2412,Z2412⟩,⟨(R u121 Z3149 121),(R (R Z7272 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4420,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5581 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,(R Z6846 u98 98),Z2623,Z2623⟩,⟨(R Z3288 u56 56),(R Z7650 u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,Z7674,(R u1 Z17 1)⟩,⟨(R u82 Z927 82),Z4532,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1621,Z5736,Z1621,Z1621⟩,⟨(R u36 Z2663 36),(R (R Z6866 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3602,(R Z7772 u104 104),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u82 Z1133 82),(R (R Z4770 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1898 101),Z6094,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2828 u56 56),(R Z7010 u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z612,Z3833,Z7836,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4886 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6554 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z753 77),Z4164,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1505,Z5178,Z1505,Z1505⟩,⟨Z2449,Z6739,Z2449,Z2449⟩,⟨Z3198,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,Z7701,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),(R Z4636 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,(R Z5870 u56 56),Z1643,Z1643⟩,⟨(R Z2698 u100 100),Z6895,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z478,Z3666,Z7788,Z478⟩,⟨Z1158,(R (R Z4799 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R Z6194 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2856 u103 103),Z7028,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3874,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1378 91),Z4912,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6596,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7228 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z778,Z4260,Z778,Z778⟩,⟨Z1524,Z5403,Z1524,Z1524⟩,⟨(R u121 Z2523 121),Z6782,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,(R Z7463 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R Z7737 u98 98),(R u65 Z117 65)⟩,⟨Z1021,Z4700,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5998 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2758,(R (R Z6939 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z506,Z3749,(R Z7804 u104 104),Z506⟩,⟨(R Z1200 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2138 u44 44),Z6334,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2910 u104 104),Z7112,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z694 u13 13),(R (R Z3992 u8 8) u72 72),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R Z6620 u104 104),Z2382,Z2382⟩,⟨(R u57 Z3106 57),(R Z7257 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,(R Z4355 u56 56),Z807,Z807⟩,⟨Z1543,Z5461,Z1543,Z1543⟩,⟨(R u82 Z2574 82),(R Z6829 u98 98),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3264,Z7482,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3550,(R (R (R Z7753 u44 44) u98 98) u108 108),Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4749 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u36 Z1821 36),Z6054,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2794,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z555 91),Z3787,(R (R Z7820 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1242,(R (R Z4846 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2211,(R Z6494 u98 98),Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7137 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z713,Z4060,Z713,Z713⟩,⟨(R u91 Z1429 91),Z5141,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,Z6714,Z2420,Z2420⟩,⟨Z3172,Z7279,Z3172,Z3172⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4444,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,Z6850,Z2632,Z2632⟩,⟨Z3293,Z7655,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,Z7679,(R u65 Z23 65)⟩,⟨(R u82 Z932 82),Z4548,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1627,(R Z5747 u56 56),Z1627,Z1627⟩,⟨Z2677,Z6872,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3615,(R (R Z7776 u44 44) u108 108),Z406⟩,⟨Z1137,(R (R Z4778 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R Z6130 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2833,(R Z7014 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R Z616 u108 108),Z3841,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1330,(R (R Z4891 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6564 u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2978 121),Z7158,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z4180,Z758,Z758⟩,⟨Z1509,Z5184,Z1509,Z1509⟩,⟨(R Z2458 u44 44),Z6744,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3202,(R Z7450 u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R (R (R Z7705 u44 44) u104 104) u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4652,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,Z5958,Z1647,Z1647⟩,⟨(R u37 Z2708 37),(R Z6907 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z483,Z3690,Z7792,Z483⟩,⟨Z1180,(R (R Z4804 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R (R Z6206 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2887,Z7047,Z2887,Z2887⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨(R u91 Z1382 91),Z4964,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2368,Z2368⟩,⟨Z3074,Z7239,Z3074,Z3074⟩⟩,⟨⟨Z784,Z4280,Z784,Z784⟩,⟨Z1528,Z5409,Z1528,Z1528⟩,⟨Z2537,(R (R Z6786 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3240,(R Z7467 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u65 Z127 65)⟩,⟨(R u82 Z1027 82),(R Z4716 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6006,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2778 u38 38),(R Z6974 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z3756,(R Z7808 u104 104),Z510⟩,⟨Z1206,(R (R Z4824 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2165 u98 98) u108 108),Z6450,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),Z7119,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u77 Z701 77),(R (R Z4004 u8 8) u72 72),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R (R Z6638 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z7263,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z815,Z4368,Z815,Z815⟩,⟨Z1548,Z5479,Z1548,Z1548⟩,⟨(R u82 Z2585 82),Z6835,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3270,Z7640,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3566,(R Z7757 u98 98),(R (R Z272 u5 5) u38 38)⟩,⟨Z1095,(R (R Z4754 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u36 Z1828 36),(R Z6064 u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2798,(R Z6998 u98 98),Z2798,Z2798⟩⟩,⟨⟨Z565,Z3811,(R (R Z7824 u44 44) u108 108),Z565⟩,⟨(R Z1250 u72 72),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2220 u108 108),Z6512,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),Z7142,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z717,Z4096,Z717,Z717⟩,⟨(R u21 Z1449 21),Z5146,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2429 u103 103),(R Z6721 u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3178,(R Z7426 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u82 Z911 82),Z4464,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1585 91),Z5636,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,Z6854,Z2644,Z2644⟩,⟨Z3297,(R Z7661 u104 104),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3302,(R (R Z7667 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u82 Z920 82),(R Z4500 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1596 91),Z5674,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2650 36),(R Z6859 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z298 u69 69),Z3574,(R Z7764 u98 98),(R Z298 u69 69)⟩,⟨(R u21 Z1104 21),(R (R Z4760 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1879 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,Z7003,Z2803,Z2803⟩⟩,⟨⟨Z592,Z3818,(R (R Z7829 u44 44) u108 108),Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2950 57),(R Z7147 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z4116,Z733,Z733⟩,⟨(R u77 Z1489 77),Z5163,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,⟨Z3188,(R Z7434 u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R Z7693 u98 98),(R u65 Z32 65)⟩,⟨(R u27 Z938 27),Z4604,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1632,(R Z5848 u56 56),Z1632,Z1632⟩,⟨Z2686,Z6879,Z2686,Z2686⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3633,(R (R Z7781 u44 44) u108 108),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1145 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,(R (R Z7019 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u77 Z650 77),Z3861,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u82 Z1348 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2341,(R (R Z6575 u44 44) u108 108),Z2341,Z2341⟩,⟨Z2998,Z7190,Z2998,Z2998⟩⟩,⟨⟨(R u77 Z764 77),Z4228,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1514,Z5191,Z1514,Z1514⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6754 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3207,Z7455,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R (R Z7716 u44 44) u108 108),Z88⟩,⟨Z1008,Z4672,Z1008,Z1008⟩,⟨Z1652,Z5986,Z1652,Z1652⟩,⟨(R u101 Z2729 101),Z6913,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z489,Z3716,(R (R (R Z7797 u44 44) u104 104) u108 108),Z489⟩,⟨Z1193,(R (R Z4810 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z6310 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,(R (R Z7075 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z686,Z3888,Z686,Z686⟩,⟨(R u91 Z1388 91),(R Z5069 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2375,(R Z6607 u104 104),Z2375,Z2375⟩,⟨Z3096,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z798 u8 8),(R Z4300 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5432,Z1534,Z1534⟩,⟨Z2562,Z6791,Z2562,Z2562⟩,⟨Z3252,(R (R Z7472 u44 44) u108 108),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3515,(R (R Z7746 u98 98) u104 104),(R Z162 u8 8)⟩,⟨Z1032,(R (R Z4733 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1782,Z6021,Z1782,Z1782⟩,⟨Z2784,(R Z6982 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),Z3775,(R Z7813 u104 104),(R u27 Z531 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,(R Z6464 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z706 77),(R (R Z4028 u8 8) u72 72),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1422 91),Z5109,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,Z6654,Z2406,Z2406⟩,⟨(R u121 Z3142 121),(R Z7269 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4408 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,(R Z5505 u56 56),Z1553,Z1553⟩,⟨Z2618,(R Z6842 u98 98),Z2618,Z2618⟩,⟨Z3280,(R Z7647 u98 98),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R (R Z7671 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u82 Z924 82),Z4520,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1615,(R Z5704 u56 56),Z1615,Z1615⟩,⟨(R u36 Z2657 36),(R (R Z6863 u44 44) u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3589,(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨Z1111,(R (R Z4765 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1890 101),Z6082,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2821,Z7007,Z2821,Z2821⟩⟩,⟨⟨Z603,Z3824,Z7833,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4882 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6548 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),(R Z7151 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z750 u13 13),Z4148,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1502,(R Z5174 u56 56),Z1502,Z1502⟩,⟨Z2443,Z6733,Z2443,Z2443⟩,⟨Z3195,Z7439,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z7698 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),Z4620,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,(R Z5857 u56 56),Z1640,Z1640⟩,⟨Z2695,Z6892,Z2695,Z2695⟩⟩,⟨⟨Z471,Z3641,Z7785,Z471⟩,⟨(R u21 Z1152 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1970 37),Z6162,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z7023,Z2850,Z2850⟩⟩,⟨⟨(R u77 Z657 77),Z3866,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1356,(R (R Z4902 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2350 u38 38),Z6588,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z4248,Z770,Z770⟩,⟨Z1518,(R Z5309 u56 56),Z1518,Z1518⟩,⟨(R (R Z2487 u104 104) u108 108),Z6760,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u1 Z101 1)⟩,⟨(R u82 Z1016 82),Z4688,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1656,Z5994,Z1656,Z1656⟩,⟨(R u101 Z2740 101),(R Z6936 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3743,(R (R (R Z7801 u44 44) u104 104) u108 108),Z499⟩,⟨(R Z1197 u85 85),(R (R Z4814 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2126,(R (R Z6322 u44 44) u108 108),Z2126,Z2126⟩,⟨Z2907,Z7109,Z2907,Z2907⟩⟩,⟨⟨Z690,(R (R Z3984 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1392 91),Z5083,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,(R Z6614 u104 104),Z2379,Z2379⟩,⟨(R Z3102 u108 108),(R Z7254 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z803 u8 8),Z4316,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5452,Z1539,Z1539⟩,⟨(R Z2567 u18 18),(R (R Z6822 u44 44) u108 108),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3260,Z7478,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3525,(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z191 u100 100)⟩,⟨Z1040,(R (R Z4742 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R Z1814 u100 100) u103 103),Z6034,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2791,Z6988,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R Z7817 u104 104),(R u91 Z548 91)⟩,⟨Z1236,(R (R Z4842 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2195 u44 44),Z6474,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),(R Z7134 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,(R (R Z4040 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1426 91),Z5127,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z6690,Z2414,Z2414⟩,⟨Z3155,(R (R Z7274 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z829 u72 72),Z4424,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5583 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2626,(R Z6847 u98 98),Z2626,Z2626⟩,⟨(R Z3289 u56 56),(R Z7652 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3310,Z7676,(R u65 Z19 65)⟩,⟨(R u82 Z929 82),Z4536,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1622,Z5737,Z1622,Z1622⟩,⟨(R u36 Z2667 36),(R (R Z6867 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3603,(R Z7773 u104 104),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u82 Z1134 82),(R (R Z4772 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1899 101),Z6098,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),(R Z7011 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z613 u108 108),Z3835,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1307,(R (R Z4887 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z6556 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 Z754 77),Z4168,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1506,(R Z5179 u56 56),Z1506,Z1506⟩,⟨Z2450,(R Z6740 u104 104),Z2450,Z2450⟩,⟨Z3199,(R Z7447 u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7702,(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4640,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,(R Z5871 u56 56),Z1644,Z1644⟩,⟨(R Z2699 u100 100),Z6899,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z480,Z3668,Z7789,Z480⟩,⟨(R u21 Z1160 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),(R Z6196 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2857 u103 103),(R Z7043 u98 98),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z3875,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1379 91),Z4914,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6598,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7230 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,Z4264,Z780,Z780⟩,⟨Z1525,(R Z5404 u56 56),Z1525,Z1525⟩,⟨(R u121 Z2525 121),(R Z6783 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,(R Z7464 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3469,(R Z7738 u98 98),(R u65 Z118 65)⟩,⟨Z1022,Z4704,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6000 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,Z6940,Z2771,Z2771⟩⟩,⟨⟨Z507,Z3750,(R Z7805 u104 104),Z507⟩,⟨Z1201,(R (R Z4820 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2150,Z6338,Z2150,Z2150⟩,⟨(R Z2911 u104 104),Z7113,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u77 Z698 77),(R (R Z3995 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1397 27),Z5089,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2385,(R Z6622 u104 104),Z2385,Z2385⟩,⟨(R u57 Z3111 57),(R (R Z7258 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z809,(R Z4356 u56 56),Z809,Z809⟩,⟨Z1545,Z5462,Z1545,Z1545⟩,⟨Z2578,Z6830,Z2578,Z2578⟩,⟨Z3265,Z7485,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3551,(R Z7754 u98 98),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4751 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u36 Z1822 36),Z6058,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2795,(R Z6995 u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z557 91),Z3789,(R (R Z7821 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1245,(R (R Z4847 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2214,Z6498,Z2214,Z2214⟩,⟨(R u121 Z2942 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,Z4072,Z714,Z714⟩,⟨(R u91 Z1430 91),Z5143,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z6716,Z2421,Z2421⟩,⟨Z3173,Z7280,Z3173,Z3173⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4448,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u27 Z1572 27),Z5601,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,Z6851,Z2639,Z2639⟩,⟨Z3294,Z7656,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3314,Z7680,(R u65 Z25 65)⟩,⟨(R u82 Z933 82),Z4552,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1628,(R Z5748 u56 56),Z1628,Z1628⟩,⟨Z2678,Z6874,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z415 1),Z3616,(R (R Z7777 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u82 Z1138 82),(R (R Z4781 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1940 101),Z6134,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2834,(R Z7015 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z617 u108 108),Z3854,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1331 u18 18),(R (R Z4892 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2329,(R Z6570 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2979 121),Z7160,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4184,Z759,Z759⟩,⟨Z1510,(R Z5187 u56 56),Z1510,Z1510⟩,⟨Z2464,Z6745,Z2464,Z2464⟩,⟨Z3203,(R Z7451 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3386,(R (R Z7712 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z982 91),Z4656,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,Z5962,Z1648,Z1648⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6908,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z484,Z3694,Z7793,Z484⟩,⟨Z1181,(R (R Z4805 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6214,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,Z7070,Z2889,Z2889⟩⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,⟨(R u91 Z1383 91),Z5005,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2369,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2369,Z2369⟩,⟨(R Z3075 u44 44),Z7242,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z787,Z4284,Z787,Z787⟩,⟨Z1529,(R Z5412 u56 56),Z1529,Z1529⟩,⟨Z2541,Z6787,Z2541,Z2541⟩,⟨Z3245,(R (R Z7468 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3508,(R (R Z7742 u98 98) u104 104),(R u65 Z129 65)⟩,⟨(R u82 Z1028 82),(R Z4720 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u36 Z1726 36),Z6010,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6975 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z511,Z3757,(R Z7809 u104 104),Z511⟩,⟨Z1212,(R (R Z4825 u8 8) u72 72),Z1212,Z1212⟩,⟨(R Z2166 u108 108),(R Z6454 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2926 57),(R (R Z7121 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z702 77),(R (R Z4008 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1401 27),Z5095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,(R (R Z6640 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u121 Z3132 121),Z7264,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z816,Z4380,Z816,Z816⟩,⟨Z1549,(R Z5490 u56 56),Z1549,Z1549⟩,⟨(R Z2588 u98 98),Z6837,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3271,(R Z7643 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3568,(R Z7758 u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1097 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u36 Z1830 36),Z6066,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2799,(R Z6999 u98 98),Z2799,Z2799⟩⟩,⟨⟨Z566,Z3813,(R (R Z7825 u44 44) u108 108),Z566⟩,⟨(R Z1251 u72 72),(R (R Z4856 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2221 u108 108),Z6514,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,Z7143,Z2946,Z2946⟩⟩,⟨⟨Z723,Z4100,Z723,Z723⟩,⟨(R Z1470 u13 13),Z5147,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2430 u103 103),Z6722,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3180,(R (R Z7427 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u82 Z913 82),Z4468,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1586 91),(R Z5649 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,Z6855,Z2645,Z2645⟩,⟨Z3298,(R Z7662 u104 104),Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3303,(R (R Z7668 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u82 Z921 82),Z4504,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u91 Z1597 91),Z5675,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,(R Z6860 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3575,(R Z7765 u98 98),Z300⟩,⟨(R u21 Z1105 21),(R (R Z4761 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1880 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,Z7004,Z2804,Z2804⟩⟩,⟨⟨Z593,Z3820,(R (R Z7830 u44 44) u108 108),Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4873 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2951 57),(R Z7148 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,Z4120,Z742,Z742⟩,⟨(R Z1495 u85 85),Z5165,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,Z6727,Z2437,Z2437⟩,⟨Z3192,Z7435,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R Z7694 u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),(R Z4608 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,(R Z5849 u56 56),Z1634,Z1634⟩,⟨Z2688,Z6880,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z447 65),Z3635,Z7782,(R u65 Z447 65)⟩,⟨Z1148,(R (R Z4792 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z6146,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2843,(R (R Z7020 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u77 Z651 77),Z3862,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u82 Z1350 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2342,(R (R Z6576 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4232,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1515,Z5199,Z1515,Z1515⟩,⟨(R (R Z2483 u104 104) u108 108),Z6755,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3208,Z7456,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R (R Z7717 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z1011 u18 18),Z4676,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1653,Z5988,Z1653,Z1653⟩,⟨(R u101 Z2732 101),Z6916,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z491,Z3722,(R (R (R Z7798 u44 44) u104 104) u108 108),Z491⟩,⟨Z1194,(R (R Z4811 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u121 Z2109 121),(R Z6312 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2898,Z7076,Z2898,Z2898⟩⟩,⟨⟨Z687,Z3891,Z687,Z687⟩,⟨(R u91 Z1389 91),Z5072,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,(R Z6608 u104 104),Z2376,Z2376⟩,⟨(R Z3099 u108 108),(R Z7251 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z799 u8 8),Z4304,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5436,Z1535,Z1535⟩,⟨(R Z2563 u18 18),(R Z6819 u98 98),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3257,Z7474,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3517,(R (R Z7747 u98 98) u104 104),(R Z188 u72 72)⟩,⟨Z1033,(R (R Z4734 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1811,Z6022,Z1811,Z1811⟩,⟨Z2786,Z6983,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z541 91),Z3776,(R Z7814 u104 104),(R u91 Z541 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4836 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2185,(R (R Z6466 u44 44) u108 108),Z2185,Z2185⟩,⟨(R u121 Z2933 121),(R Z7131 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z707 77),(R (R Z4032 u8 8) u72 72),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,Z6658,Z2407,Z2407⟩,⟨(R u121 Z3143 121),(R Z7270 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z826,Z4412,Z826,Z826⟩,⟨(R u27 Z1554 27),(R Z5538 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2619,(R Z6843 u98 98),Z2619,Z2619⟩,⟨Z3283,(R Z7648 u98 98),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R (R Z7672 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u82 Z925 82),Z4524,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1618,Z5730,Z1618,Z1618⟩,⟨(R u36 Z2661 36),(R (R Z6864 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3596,(R Z7770 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨Z1115,(R (R Z4766 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1891 101),Z6086,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z7008,Z2824,Z2824⟩⟩,⟨⟨Z605,Z3825,Z7834,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4883 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6550 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z751 77),Z4156,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨Z2444,Z6737,Z2444,Z2444⟩,⟨Z3196,Z7440,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z7699,(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z4624,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,(R Z5863 u56 56),Z1641,Z1641⟩,⟨(R Z2696 u100 100),(R Z6893 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z472,Z3661,Z7786,Z472⟩,⟨Z1155,(R (R Z4797 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u37 Z1971 37),Z6166,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2853 u103 103),Z7024,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u77 Z660 77),Z3868,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u27 Z1363 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u38 38),Z6590,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7196,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z775,Z4252,Z775,Z775⟩,⟨Z1519,Z5354,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z6761,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R Z7735 u98 98),(R u65 Z115 65)⟩,⟨(R u82 Z1018 82),Z4692,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1657,Z5995,Z1657,Z1657⟩,⟨(R Z2748 u85 85),Z6937,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z501,Z3746,(R (R (R Z7802 u44 44) u104 104) u108 108),Z501⟩,⟨(R Z1198 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2135,(R (R Z6324 u44 44) u108 108),Z2135,Z2135⟩,⟨(R Z2908 u104 104),(R Z7110 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z691,(R (R Z3988 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1393 91),(R Z5084 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,(R Z6616 u104 104),Z2380,Z2380⟩,⟨(R Z3103 u108 108),(R Z7255 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z804,Z4328,Z804,Z804⟩,⟨Z1540,Z5457,Z1540,Z1540⟩,⟨Z2568,Z6823,Z2568,Z2568⟩,⟨Z3262,Z7479,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3545,(R (R (R Z7751 u44 44) u98 98) u108 108),(R (R Z192 u72 72) u100 100)⟩,⟨(R u21 Z1044 21),(R (R Z4745 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1815 u100 100),Z6042,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2792,(R Z6992 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R (R Z7818 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1238,(R (R Z4843 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2207,Z6478,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7135 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,(R (R Z4044 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1427 91),Z5135,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6698,Z2415,Z2415⟩,⟨Z3158,(R (R Z7276 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4428,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2627,(R Z6848 u104 104),Z2627,Z2627⟩,⟨Z3291,(R (R Z7653 u44 44) u108 108),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,Z7677,(R u65 Z21 65)⟩,⟨(R u82 Z930 82),(R Z4540 u56 56),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1624,Z5740,Z1624,Z1624⟩,⟨Z2674,(R (R Z6868 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3613,(R Z7774 u104 104),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1135,(R (R Z4776 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z6102,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),(R Z7012 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3839,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1328 u18 18),(R (R Z4888 u8 8) u72 72),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z6558 u98 98),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2976 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,(R Z4175 u56 56),Z755,Z755⟩,⟨Z1507,Z5180,Z1507,Z1507⟩,⟨Z2451,(R (R Z6741 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3200,(R Z7448 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z7703,(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4644,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,(R (R Z5927 u44 44) u108 108),Z1645,Z1645⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨Z481,Z3670,Z7790,Z481⟩,⟨(R u21 Z1162 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u36 Z2016 36),Z6198,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R Z2858 u103 103),Z7044,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3876,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1380 91),(R Z4917 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨Z3052,(R (R Z7231 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z781,Z4268,Z781,Z781⟩,⟨Z1526,Z5405,Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z6784,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,(R Z7465 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R Z7739 u98 98),(R u65 Z125 65)⟩,⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6972 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z508,Z3752,(R Z7806 u104 104),Z508⟩,⟨Z1202,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1202,Z1202⟩,⟨Z2162,Z6340,Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z7116,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 Z699 77),(R (R Z3996 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1398 27),Z5090,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R Z6624 u104 104),Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z7261,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4360,Z810,Z810⟩,⟨Z1546,Z5463,Z1546,Z1546⟩,⟨(R u82 Z2580 82),(R (R Z6832 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3267,(R Z7633 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3563,(R Z7755 u98 98),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4752 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u36 Z1824 36),Z6060,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2796,(R Z6996 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z558 91),Z3792,(R (R Z7822 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),(R (R Z4848 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2217 u108 108),Z6500,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),Z7139,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z715,Z4080,Z715,Z715⟩,⟨Z1446,(R Z5144 u56 56),Z1446,Z1446⟩,⟨Z2424,Z6719,Z2424,Z2424⟩,⟨Z3174,Z7282,Z3174,Z3174⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4456 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1580 91),(R Z5604 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,Z6852,Z2641,Z2641⟩,⟨Z3295,Z7658,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3315,(R Z7688 u98 98),(R u65 Z26 65)⟩,⟨(R u82 Z934 82),Z4592,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1629,(R Z5749 u56 56),Z1629,Z1629⟩,⟨Z2680,Z6875,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R (R Z7778 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u82 Z1139 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1941 101),Z6136,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2836,(R (R Z7016 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u77 Z645 77),Z3858,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u82 Z1344 82),(R (R Z4893 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2332,(R Z6572 u104 104),Z2332,Z2332⟩,⟨(R u121 Z2980 121),Z7161,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4192,Z760,Z760⟩,⟨Z1511,(R Z5188 u56 56),Z1511,Z1511⟩,⟨Z2465,Z6746,Z2465,Z2465⟩,⟨Z3204,(R Z7452 u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,(R (R Z7713 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z985,(R Z4660 u56 56),Z985,Z985⟩,⟨Z1649,Z5969,Z1649,Z1649⟩,⟨(R u37 Z2714 37),(R Z6909 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z485,Z3696,Z7794,Z485⟩,⟨Z1182,(R (R Z4806 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z6226,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2890,(R Z7072 u98 98),Z2890,Z2890⟩⟩,⟨⟨Z683,Z3882,Z683,Z683⟩,⟨(R u91 Z1384 91),Z5041,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2370,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2370,Z2370⟩,⟨(R Z3076 u44 44),Z7244,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z789,Z4288,Z789,Z789⟩,⟨Z1530,Z5422,Z1530,Z1530⟩,⟨Z2547,Z6788,Z2547,Z2547⟩,⟨Z3246,(R (R Z7469 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3509,(R (R Z7743 u98 98) u104 104),(R u65 Z130 65)⟩,⟨(R u82 Z1029 82),Z4724,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1737 u38 38),Z6014,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2780,Z6976,Z2780,Z2780⟩⟩,⟨⟨Z512,Z3760,(R Z7810 u104 104),Z512⟩,⟨(R Z1222 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6456 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z7122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 Z703 77),(R (R Z4016 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1403 27),(R Z5098 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R (R Z6642 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z819,Z4388,Z819,Z819⟩,⟨Z1550,Z5491,Z1550,Z1550⟩,⟨Z2594,(R Z6839 u98 98),Z2594,Z2594⟩,⟨Z3274,(R (R Z7644 u98 98) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3569,(R Z7759 u98 98),(R (R Z295 u69 69) u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u36 Z1831 36),Z6068,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2800,(R Z7000 u98 98),Z2800,Z2800⟩⟩,⟨⟨Z576,Z3814,(R (R Z7826 u44 44) u108 108),Z576⟩,⟨(R Z1252 u72 72),(R (R Z4857 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2222,(R Z6534 u98 98),Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7144,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,(R Z4108 u56 56),Z724,Z724⟩,⟨(R u77 Z1476 77),Z5158,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2432 u103 103),(R Z6723 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3181,Z7428,Z3181,Z3181⟩⟩,⟨⟨(R u82 Z914 82),Z4480,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2646,Z2646⟩,⟨Z3299,(R Z7663 u104 104),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3304,(R (R Z7669 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u82 Z922 82),Z4508,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1598 91),Z5677,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u36 Z2655 36),(R Z6861 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3577,(R Z7766 u98 98),(R (R Z321 u5 5) u8 8)⟩,⟨Z1109,(R (R Z4762 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1885 37),Z6078,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z7005,Z2805,Z2805⟩⟩,⟨⟨Z596,Z3822,(R (R Z7831 u44 44) u108 108),Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4874 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2299 u13 13),(R (R (R Z6544 u44 44) u98 98) u108 108),(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u57 Z2952 57),(R Z7149 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z747 u13 13),Z4131,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨Z2438,Z6729,Z2438,Z2438⟩,⟨Z3193,(R (R Z7437 u44 44) u108 108),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R Z7695 u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z945 27),Z4612,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1635,(R Z5853 u56 56),Z1635,Z1635⟩,⟨Z2691,Z6881,Z2691,Z2691⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3637,Z7783,(R u77 (R u65 Z450 65) 77)⟩,⟨(R u21 Z1150 21),(R (R Z4794 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1962 37),Z6150,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2845,(R (R Z7021 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u77 Z654 77),Z3863,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u82 Z1351 82),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2345,Z6578,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7192 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u77 Z766 77),(R Z4240 u56 56),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1516,Z5211,Z1516,Z1516⟩,⟨(R Z2485 u104 104),(R Z6756 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3209,Z7458,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,Z7719,(R u1 Z99 1)⟩,⟨(R Z1013 u18 18),(R Z4680 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1654,(R Z5990 u98 98),Z1654,Z1654⟩,⟨(R u101 Z2734 101),Z6934,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3739,(R (R (R Z7799 u44 44) u104 104) u108 108),Z497⟩,⟨(R Z1195 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2112,Z6314,Z2112,Z2112⟩,⟨Z2900,Z7077,Z2900,Z2900⟩⟩,⟨⟨Z688,(R (R Z3976 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1390 91),Z5073,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R Z6610 u104 104),Z2377,Z2377⟩,⟨Z3100,(R Z7252 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z801 u8 8),Z4308,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5441,Z1537,Z1537⟩,⟨(R Z2564 u18 18),Z6820,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3258,Z7476,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3519,(R (R (R Z7748 u44 44) u98 98) u108 108),(R (R Z189 u72 72) u100 100)⟩,⟨Z1034,(R (R Z4736 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R Z1812 u100 100) u103 103),Z6023,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2788,(R (R Z6985 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z544 91),Z3778,(R Z7815 u104 104),(R u91 Z544 91)⟩,⟨Z1232,(R (R Z4838 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2193 u44 44),(R (R Z6468 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7132 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z708,(R (R (R Z4035 u8 8) u56 56) u72 72),Z708,Z708⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z6670,Z2411,Z2411⟩,⟨(R u121 Z3144 121),(R Z7271 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4416,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),(R Z5555 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2621,(R Z6845 u98 98),Z2621,Z2621⟩,⟨(R Z3286 u56 56),(R Z7649 u98 98),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3308,Z7673,(R u1 Z15 1)⟩,⟨(R u82 Z926 82),Z4528,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1620,(R Z5734 u56 56),Z1620,Z1620⟩,⟨Z2662,(R (R Z6865 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R Z326 u5 5),Z3599,(R Z7771 u104 104),(R Z326 u5 5)⟩,⟨(R u82 Z1132 82),(R (R Z4767 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1892 101),Z6090,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z608,Z3830,Z7835,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z6552 u98 98),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z2973 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z752 77),Z4163,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨Z2445,(R Z6738 u98 98),Z2445,Z2445⟩,⟨Z3197,(R (R Z7445 u98 98) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7700,(R u1 Z39 1)⟩,⟨(R u91 Z970 91),Z4628,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,(R Z5869 u56 56),Z1642,Z1642⟩,⟨(R Z2697 u100 100),(R (R Z6894 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z475,Z3663,Z7787,Z475⟩,⟨Z1157,(R (R Z4798 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z6190,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u103 103),Z7026,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3873,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1377 27),Z4910,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6594,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7199,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,Z4256,Z777,Z777⟩,⟨Z1520,(R Z5399 u56 56),Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z6762,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3232,(R Z7462 u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R Z7736 u98 98),(R u65 Z116 65)⟩,⟨(R u82 Z1019 82),(R Z4696 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1658,Z5996,Z1658,Z1658⟩,⟨Z2753,(R Z6938 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z504,Z3747,(R Z7803 u104 104),Z504⟩,⟨Z1199,(R (R Z4817 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2137,Z6328,Z2137,Z2137⟩,⟨(R Z2909 u104 104),(R (R Z7111 u44 44) u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z692 u13 13),(R (R Z3991 u8 8) u72 72),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨Z2381,(R Z6618 u104 104),Z2381,Z2381⟩,⟨Z3105,(R Z7256 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z806,Z4352,Z806,Z806⟩,⟨Z1541,(R Z5460 u56 56),Z1541,Z1541⟩,⟨(R u82 Z2571 82),Z6825,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3263,Z7481,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3546,(R (R (R Z7752 u44 44) u98 98) u108 108),(R (R Z193 u72 72) u100 100)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4746 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u36 Z1819 36),Z6044,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2793,(R (R Z6993 u98 98) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R (R Z7819 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1240,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1240,Z1240⟩,⟨Z2209,Z6482,Z2209,Z2209⟩,⟨(R u121 Z2940 121),(R Z7136 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,(R (R Z4048 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1428 91),Z5140,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,Z6706,Z2418,Z2418⟩,⟨Z3160,Z7278,Z3160,Z3160⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4436,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1566 27),Z5591,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2630,(R (R Z6849 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3292,Z7654,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,Z7678,(R u65 Z22 65)⟩,⟨(R u82 Z931 82),Z4544,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1626,Z5745,Z1626,Z1626⟩,⟨Z2675,Z6869,Z2675,Z2675⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3614,(R Z7775 u104 104),(R (R Z352 u69 69) u103 103)⟩,⟨Z1136,(R (R Z4777 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6110,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R Z2831 u56 56),(R Z7013 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3840,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1329 u18 18),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z6562 u98 98),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2977 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,(R Z4176 u56 56),Z757,Z757⟩,⟨Z1508,(R Z5183 u56 56),Z1508,Z1508⟩,⟨Z2455,Z6742,Z2455,Z2455⟩,⟨Z3201,(R Z7449 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,Z7704,(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,Z5954,Z1646,Z1646⟩,⟨(R u37 Z2703 37),Z6906,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z482,Z3689,Z7791,Z482⟩,⟨(R u21 Z1164 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6202 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2886,(R Z7045 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3879,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1381 91),Z4957,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2367,Z2367⟩,⟨(R Z3073 u44 44),(R Z7238 u98 98),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z783,Z4272,Z783,Z783⟩,⟨Z1527,(R Z5408 u56 56),Z1527,Z1527⟩,⟨(R u121 Z2532 121),(R Z6785 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3239,(R Z7466 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R Z7740 u98 98),(R u65 Z126 65)⟩,⟨(R u82 Z1026 82),(R Z4712 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6004 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6973,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z509,Z3754,(R Z7807 u104 104),Z509⟩,⟨Z1203,(R (R Z4823 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2164 u98 98) u108 108),Z6346,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2917 57),(R Z7118 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 Z700 77),(R (R Z4000 u8 8) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1399 27),Z5091,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R (R Z6636 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u57 Z3117 57),Z7262,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z813,Z4364,Z813,Z813⟩,⟨Z1547,Z5474,Z1547,Z1547⟩,⟨(R u82 Z2582 82),Z6833,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3268,(R (R Z7636 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3564,(R Z7756 u98 98),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4753 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u36 Z1825 36),(R Z6062 u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2797,(R Z6997 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z560,Z3810,(R (R Z7823 u44 44) u108 108),Z560⟩,⟨Z1249,(R (R Z4852 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2219 u108 108),(R (R Z6506 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),Z7140,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4088,Z716,Z716⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2427,Z6720,Z2427,Z2427⟩,⟨Z3175,(R Z7424 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u82 Z910 82),Z4460,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z6853,Z2642,Z2642⟩,⟨Z3296,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3316,(R (R (R Z7690 u44 44) u98 98) u108 108),(R u65 Z27 65)⟩,⟨(R u82 Z935 82),Z4596,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1630,Z5800,Z1630,Z1630⟩,⟨Z2682,Z6876,Z2682,Z2682⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3620,(R (R Z7779 u44 44) u108 108),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u82 Z1140 82),(R (R Z4783 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6138 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2837,(R (R Z7017 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u77 Z647 77),Z3859,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1345,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1345,Z1345⟩,⟨Z2335,(R (R Z6573 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u121 Z2981 121),Z7163,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z761 77),Z4212,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1512,(R Z5189 u56 56),Z1512,Z1512⟩,⟨Z2471,Z6749,Z2471,Z2471⟩,⟨Z3205,(R Z7453 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3390,(R (R Z7714 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨Z989,Z4664,Z989,Z989⟩,⟨Z1650,Z5970,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6911,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z486,Z3708,Z7795,Z486⟩,⟨Z1183,(R (R Z4807 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2100 121),Z6304,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2892,Z7073,Z2892,Z2892⟩⟩,⟨⟨Z684,Z3883,Z684,Z684⟩,⟨(R u91 Z1385 91),Z5065,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,(R Z6605 u104 104),Z2371,Z2371⟩,⟨Z3089,(R Z7248 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z793,Z4292,Z793,Z793⟩,⟨Z1531,(R Z5427 u56 56),Z1531,Z1531⟩,⟨Z2553,Z6789,Z2553,Z2553⟩,⟨Z3247,(R (R Z7470 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z141,Z3510,(R (R Z7744 u98 98) u104 104),Z141⟩,⟨(R u82 Z1030 82),Z4728,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨Z2781,Z6977,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z518 27),Z3762,(R Z7811 u104 104),(R u27 Z518 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4827 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),Z6458,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2930 121),(R Z7128 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z704 77),(R (R Z4020 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u27 Z1404 27),Z5099,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R (R Z6646 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u121 Z3137 121),(R Z7266 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z822,Z4396,Z822,Z822⟩,⟨Z1551,Z5492,Z1551,Z1551⟩,⟨Z2600,(R (R Z6840 u98 98) u104 104),Z2600,Z2600⟩,⟨Z3276,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3570,(R Z7761 u98 98),(R (R Z296 u69 69) u72 72)⟩,⟨(R u21 Z1099 21),(R (R Z4757 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u36 Z1834 36),(R Z6070 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2801,(R Z7001 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z577,Z3816,(R (R Z7827 u44 44) u108 108),Z577⟩,⟨(R Z1253 u72 72),(R (R Z4858 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2276,(R Z6536 u98 98),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z729,Z4112,Z729,Z729⟩,⟨Z1477,Z5159,Z1477,Z1477⟩,⟨(R Z2433 u103 103),(R (R Z6724 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3186,Z7429,Z3186,Z3186⟩⟩,⟨⟨(R u82 Z916 82),Z4488,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1591 91),(R Z5659 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,(R Z6857 u104 104),Z2647,Z2647⟩,⟨Z3300,(R Z7664 u104 104),Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37531 ok37531)
