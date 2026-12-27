import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s37314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 1135039060579942512) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112161730035853) (lf 3293515) (lf 112161730035853) (lf 112161730035853)) (node (lf 104465417232526) (lf 102266661453876) (lf 104465417232526) (lf 104465417232526)) (node (lf 120960574963860) (lf 806234502648332300) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129722695761) (lf 846758101188575252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 828750302635278484) (lf 13087506460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564839) (lf 9150539907251877609496) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1112497971423395888) (lf 123709890928797) (lf 123709890928797)) (node (lf 1040503) (lf 120957285662756) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 1008913530592428078) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 8264979106917989695528) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005126304) (lf 6051171644292049518604) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 115457138711704186634616894) (lf 891816087694917692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 10920940896786848227366) (lf 98966515908636) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876623) (lf 9150539925943575281722) (lf 876623) (lf 876623)) (node (lf 137454793089250) (lf 1152999578522697742) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 1220755) (lf 3293535) (lf 1220755) (lf 1220755)) (node (lf 106114751783081) (lf 139650862661696) (lf 106114751783081) (lf 106114751783081)) (node (lf 712789) (lf 9529876494) (lf 712789) (lf 712789)) (node (lf 141303419314353) (lf 8707854076080038838292) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 33537050976269) (lf 16107724912) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 810742501396086812) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 13288529990) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315186360) (lf 13288128554) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123705863954589) (lf 1135014320561684532) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 7674566187574735667212) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023743073) (lf 127558113624156) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1105927) (lf 3260715) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601226) (lf 11544100904) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14832738445) (lf 8412724220483030745172) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091565) (lf 140747018862606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482931) (lf 138553498501216) (lf 1482931) (lf 1482931)) (node (lf 794649) (lf 98417028448288) (lf 794649) (lf 794649)) (node (lf 2056439) (lf 8117414157129253093408) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 107213927809064) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845873339) (lf 9150539909450900865052) (lf 16845873339) (lf 16845873339)) (node (lf 53332690051153) (lf 16577790056) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889607277) (lf 1062970465587003434) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 2886000675) (lf 963886881576763476) (lf 2886000675) (lf 2886000675)) (node (lf 35738221944865) (lf 1116998272247857216) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108013067185963174) (lf 76973196263436) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304359002353) (lf 8191345269503022563398) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 10201645188) (lf 3473719) (lf 10201645188) (lf 10201645188)) (node (lf 1062952877965025420) (lf 16107536496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15034097868) (lf 9298240000213807661152) (lf 15034097868) (lf 15034097868)) (node (lf 110621361578709332567834702) (lf 6936696429023057936404) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 8264843990133075312664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794259) (lf 1044933530847346724) (lf 1794259) (lf 1794259)) (node (lf 8389566565) (lf 8191291205416773091360) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844549654) (lf 107214062059566) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557187765) (lf 1144008874627416104) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 1062963873282097232) (lf 6510223393) (lf 6510223393)) (node (lf 141304224653533) (lf 8560280138883256778800) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413531813) (lf 1026943873429831776) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171361) (lf 1144050656337707128) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454227497) (lf 140746884644876) (lf 62129454227497) (lf 62129454227497)) (node (lf 141303956250817) (lf 8707908158857985982556) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 90119) (lf 3260687) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 5839118407) (lf 9371972905825460846638) (lf 5839118407) (lf 5839118407)) (node (lf 1080992019110461608) (lf 6936714440123032567822) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961593097067773902854) (lf 3293521) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283796) (lf 12013633548) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129722499121) (lf 122055723565076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102265185861778) (lf 13087653934) (lf 102265185861778) (lf 102265185861778)) (node (lf 2023591) (lf 8855446045267516456984) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1112511165563125808) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 11006754852) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293663) (lf 1135014320159031342) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 8265006128515753967656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 8117206980551277395980) (lf 15504023779) (lf 15504023779)) (node (lf 1153061709118619838) (lf 122059079008326) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 123155772080156) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063621130) (lf 8855446067257749012544) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639371844329750628) (lf 792711607125147662) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967255) (lf 891811142040076302) (lf 8120967255) (lf 8120967255)) (node (lf 1085497268139327664) (lf 90170691190816) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478020867438799912972) (lf 878294296514854936) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12953526441) (lf 1008900885000749084) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 13959618640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833435) (lf 15570108458) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677893785) (lf 1080971125435793466) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 810743601981456430) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 90169349013516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590881) (lf 127558247841886) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1171591) (lf 3211569) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 123156577386536) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 8486529211176512684116) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 891790798927478798) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136316053) (lf 3260783) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 936847139521822752) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 120957017227296) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682637) (lf 878307491728326696) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 9298185919634883772444) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 974958) (lf 8657838175) (lf 8657838175)) (node (lf 68726792364093) (lf 103365904662576) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1017911383462019235) (lf 1080980466318344203) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862469153) (lf 1117009267364134996) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 792710507613519884) (lf 1908841) (lf 1908841)) (node (lf 141304358969569) (lf 999907976310145094) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11275534468) (lf 3522875) (lf 11275534468) (lf 11275534468)) (node (lf 34637904994347) (lf 98967723868206) (lf 34637904994347) (lf 34637904994347)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 8117288049742616723476) (lf 1974385) (lf 1974385))) (node (node (lf 14429708439) (lf 3416479) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 783720903363379224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605853) (lf 1466410) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 8707854082677108604960) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966595743) (lf 123158389948512) (lf 14966595743) (lf 14966595743)) (node (lf 103916399665325) (lf 8412499016312405999656) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 1062970470351863900) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527037) (lf 1044931877956026416) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905424130181) (lf 1117015865977405536) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 8265006131814288850990) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098345) (lf 8117504218126684389388) (lf 8121098345) (lf 8121098345)) (node (lf 9482770506747171700928) (lf 1153042459476738140) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 105563317338136) (lf 15503581351) (lf 15503581351)) (node (lf 117661100425350) (lf 9298239972726016966702) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925227) (lf 8191093037137563779086) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 3195229) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381430824) (lf 131953878499386) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631495) (lf 999876089398845452) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926083956785) (lf 140747421515796) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119859250970770) (lf 14228676692) (lf 119859250970770) (lf 119859250970770)) (node (lf 4362543157) (lf 9372062965723380514840) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 12617932860) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 8707854084876131860516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53330676293657) (lf 954862082686738484) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 8412670153098246389800) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 140750776959046) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 138548935098396) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 9150666030031676768320) (lf 1794243) (lf 1794243)) (node (lf 132507057873125) (lf 8560136005003482988558) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320616) (lf 131955757547606) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120885273) (lf 1153019920428040206) (lf 8120885273) (lf 8120885273)) (node (lf 1007733) (lf 87968312541216) (lf 1007733) (lf 1007733))) (node (node (lf 12684894365) (lf 1008913529116033048) (lf 12684894365) (lf 12684894365)) (node (lf 16711622825) (lf 8855220867485170778140) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 14764925020) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 936857579513495594) (lf 16980599003) (lf 16980599003))) (node (node (lf 864779649745649816) (lf 963877535526600768) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 837768498280611892) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 8191093036038052151308) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889394241) (lf 129757942218856) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 11678351406) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 9298239993616737894484) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007367613317292) (lf 8191345238716696985614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 139653412798566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255168603) (lf 11006271524) (lf 8255168603) (lf 8255168603)) (node (lf 1859763) (lf 10738319392) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730837) (lf 1026927928699289640) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 9150539910550412492830) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 990900781685899334) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768221) (lf 122057602613296) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10773132748219717271556) (lf 1135023667417153620) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 96718788228421268019740704) (lf 1144037462198173792) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273498665) (lf 846753703142064140) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358772929) (lf 990906274613526608) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 117659421818926) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 9372026978707803340900) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 9932455956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 1515699) (lf 1116987275789402136) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 122057803939882) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549861) (lf 9445732852826087604256) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326799) (lf 131952938975299) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 7084360464600666636328) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 1062971569863491678) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 122058407919676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113757855906) (lf 1080989267981631588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7121298999747529801888) (lf 9298023799943902789678) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132506789404901) (lf 999876090472939532) (lf 132506789404901) (lf 132506789404901)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 131951596797976) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094343) (lf 9298167918430513791028) (lf 7047094343) (lf 7047094343)) (node (lf 7449960491) (lf 891790796242894862) (lf 7449960491) (lf 7449960491))) (node (node (lf 11678236815) (lf 3342685) (lf 11678236815) (lf 11678236815)) (node (lf 1369155863667154984) (lf 123158187999296) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1108003719927611542) (lf 806232303759261710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347153) (lf 8191291198819703324692) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543129) (lf 7084306414808068325404) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 1112510066856788028) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284712) (lf 936845484885409834) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625756967207516225560) (lf 1026927929504596020) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 8855464068462118993960) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 666609718046916620) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841345) (lf 129756331606096) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1351813) (lf 3522857) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 123155906297886) (lf 15637815465) (lf 15637815465)) (node (lf 14832771277) (lf 9372062987713613070400) (lf 14832771277) (lf 14832771277)) (node (lf 139104127639725) (lf 122055320911886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 991317) (lf 16577101844) (lf 991317) (lf 991317)) (node (lf 2056437) (lf 8191147090228696973344) (lf 2056437) (lf 2056437))) (node (node (lf 14832345237) (lf 1144021517937393688) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665770) (lf 9371756723147742019612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621446814) (lf 16577708126) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816699) (lf 990906273405468714) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079192) (lf 1080971125838446656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1135009372222488634) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 9395585036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926084087873) (lf 140753327095916) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 14362706006) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 9150666042126304673878) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 9445723835731228196878) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810651) (lf 891811143516471332) (lf 1810651) (lf 1810651)) (node (lf 8389599349) (lf 8191246169420499304480) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022421519) (lf 1134999473395925003) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 810742502201393192) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 1062958375723958342) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067049149) (lf 140749300564016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517145063587) (lf 1035945575126450262) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691323553) (lf 1117024660526923888) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500754985) (lf 122055186694156) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224686305) (lf 9445732879214366670928) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1206980094170578948) (lf 3547567) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105015240155279) (lf 131953073193006) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820693) (lf 9372081028500401651824) (lf 6241820693) (lf 6241820693)) (node (lf 70926084202577) (lf 792714905660030996) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10805780629) (lf 3178881) (lf 10805780629) (lf 10805780629)) (node (lf 2023609) (lf 7896161310237346398232) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 140749501890602) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095695) (lf 139651064365182) (lf 12819095695) (lf 12819095695)) (node (lf 139101174472877) (lf 9371756729744811786280) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345375905) (lf 1153049059969204328) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872510601273245884) (lf 140750105870396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8412526040113757855876) (lf 1080990367493259366) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933327044768) (lf 8855392014166615818286) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789404841) (lf 1152998479011627020) (lf 132506789404841) (lf 132506789404841)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 1144046259834699888) (lf 11342766243) (lf 11342766243)) (node (lf 1728707) (lf 9371954891426951331886) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 7305631307199385174030) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 855780697969049742) (lf 105565196386356) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269653364884) (lf 806241099718197260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695729) (lf 108861583835156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671595667) (lf 13087522846) (lf 10671595667) (lf 10671595667)) (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 936847140595564592) (lf 139103322218701) (lf 139103322218701)) (node (lf 974951) (lf 122056797306916) (lf 974951) (lf 974951))) (node (node (lf 8191210140627843072142) (lf 1080959575597277230) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 9150422822457658785832) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 78074720927756) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985951) (lf 990895279497248828) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848227364) (lf 105563585773596) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 647179) (lf 9298167921729048674362) (lf 647179) (lf 647179)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 117661971955796) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120885333) (lf 12013649934) (lf 8120885333) (lf 8120885333)) (node (lf 132506789224625) (lf 990873289264693268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 51129237020685) (lf 16644595832) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 837764099160358940) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 16577511494) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 13959299114) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 9298275998224501112872) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 8117288045344570212364) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023743041) (lf 129757136912476) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 1543626759) (lf 1543626759)) (node (lf 10994736881380117200906) (lf 95668786282536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906480269) (lf 8855446078252865290324) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 8117459183229922230286) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532083) (lf 139653010145376) (lf 1532083) (lf 1532083)) (node (lf 8120967193) (lf 10737836064) (lf 8120967193) (lf 8120967193)) (node (lf 2023651) (lf 846764698258341920) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638229) (lf 878297596123529256) (lf 103914654638229) (lf 103914654638229)) (node (lf 16845889723) (lf 8855401011470265925660) (lf 16845889723) (lf 16845889723)) (node (lf 70925010329693) (lf 15839158380) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 120953661784106) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6644129827) (lf 1008922871206674499) (lf 6644129827) (lf 6644129827)) (node (lf 70922862567473) (lf 1135012670757371968) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076843046387410583718) (lf 1152998479011069964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002337) (lf 990900777055387718) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11275387012) (lf 3359035) (lf 11275387012) (lf 11275387012)) (node (lf 1062952877763625100) (lf 16644407416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16107839692) (lf 9372026976508780085344) (lf 16107839692) (lf 16107839692)) (node (lf 110620845065368920025317422) (lf 87970862596116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 9150287705672744402968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056411) (lf 1062947929356861476) (lf 2056411) (lf 2056411)) (node (lf 8389566549) (lf 936836690805915680) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805829783) (lf 107214464712756) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187757) (lf 6641611585233067819048) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838113) (lf 114361222676560) (lf 8657838113) (lf 8657838113)) (node (lf 141304224653501) (lf 8707854091473201627184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552453) (lf 1035951072684589152) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 1144052855360962684) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 8191246158425383026700) (lf 8121032805) (lf 8121032805)) (node (lf 141303956119745) (lf 1044956067211837532) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 85772107743256) (lf 11745419427) (lf 11745419427)) (node (lf 6912925767) (lf 9150620984139798331438) (lf 6912925767) (lf 6912925767)) (node (lf 1117020816129425576) (lf 90169483231246) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9961593105863866925062) (lf 3342673) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 9396215820) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 127553281785876) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 119857371906194) (lf 13087703092) (lf 119857371906194) (lf 119857371906194)) (node (lf 2023575) (lf 9150593950447406153752) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 98418102747184) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023639) (lf 140748495257636) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 1144021519413788718) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 9150449844055423057960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 639588120282644492) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 127556637229126) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637749927) (lf 125354795368476) (lf 15637749927) (lf 15637749927)) (node (lf 1679555) (lf 9150593972437638709312) (lf 1679555) (lf 1679555)) (node (lf 1639378441600868458) (lf 103363622961166) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510272537) (lf 1044933529370951694) (lf 6510272537) (lf 6510272537)) (node (lf 1153054011597390000) (lf 7674584212968361459744) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10478164998020239958036) (lf 878307490654584856) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12953526425) (lf 1135001674567352348) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 16577593424) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 15838576682) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863938201) (lf 1116999922454822970) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 864786797510000686) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 7305649320498383061004) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590849) (lf 129757271130206) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1237127) (lf 3260721) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 126455112319016) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 8855464092651374805076) (lf 5436465167) (lf 5436465167)) (node (lf 8855504637150434525356) (lf 9445624756539425865742) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 1112511164489383968) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 122056528871456) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 954870334661230632) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 7822176178857304195102) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338081) (lf 2023534) (lf 6510338081) (lf 6510338081)) (node (lf 114852675792889672658419772) (lf 108863462883376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351717) (lf 1080980466318344259) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 1144030865128407124) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129454243941) (lf 103363488743436) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358969537) (lf 1062958371093446726) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 106507) (lf 3309885) (lf 106507) (lf 106507)) (node (lf 26941189349391) (lf 102266258800686) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430150867) (lf 9150621013826612281444) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 90169885884436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 3441021) (lf 14429642887) (lf 14429642887)) (node (lf 466983) (lf 864785696656195608) (lf 466983) (lf 466983)) (node (lf 68725987057749) (lf 2023466) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114405) (lf 990879886334459936) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357582479) (lf 125357413204068) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 9297942731852075089960) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 1112518865097424988) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664395965) (lf 108864268189756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 8412580084404233699374) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642281) (lf 8191345237617185357836) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171569856) (lf 1062971565232980062) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 116558433779736) (lf 15503515783) (lf 15503515783)) (node (lf 126457193447558) (lf 8264979113515059462196) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449976939) (lf 9445471634152094990350) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3244381) (lf 95668115988614) (lf 95668115988614)) (node (lf 11216124835161333678120) (lf 136351925076026) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122609976533143) (lf 98415686828044) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347177) (lf 7674737328758622568468) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 774706007795548188) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 12617441340) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956283625) (lf 9445723847825856102436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625612834976808796184) (lf 954870335466537012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 59930430972003) (lf 7305577262904345001996) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023841401) (lf 120960238452816) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 2483200005) (lf 2483200005)) (node (lf 12416524453) (lf 139648446742556) (lf 12416524453) (lf 12416524453)) (node (lf 1925315) (lf 9298239982621621616704) (lf 1925315) (lf 1925315)) (node (lf 139104396091627) (lf 108861181181966) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328744) (lf 136353804124246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794709) (lf 98416223141908) (lf 794709) (lf 794709)) (node (lf 1007715) (lf 96767761055776) (lf 1007715) (lf 1007715))) (node (node (lf 14832378013) (lf 1080971123154092056) (lf 14832378013) (lf 14832378013)) (node (lf 16711622809) (lf 9297942725255005323292) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 16577691740) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980598971) (lf 990900775847247914) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008894837821505688) (lf 1008913531800387648) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 864790096044884020) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455)) (node (lf 70926621089889) (lf 15570157672) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 12081004596) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 8855446079352376918102) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 8560280120191559106574) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230218758660702340) (lf 3359091) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 136355548954736) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 12013830180) (lf 14967087323) (lf 14967087323)) (node (lf 1728691) (lf 140748226822176) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730829) (lf 1035935127954047016) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 999907980940656710) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768189) (lf 127555160834096) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10773348921001831055364) (lf 1144030866671910996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691421873) (lf 1035953270164340836) (lf 106115691421873) (lf 106115691421873)) (node (lf 66528037642343) (lf 108861046964236) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751857) (lf 9445723872015111913552) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1206980094170578948) (lf 3408193) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 34637770743823) (lf 123156980039726) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 891794094777778196) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 1135001674298916888) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 127555362160682) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549845) (lf 1062937480372518944) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 131954482970736) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 8264952085320225423400) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 122057804071006) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345000124) (lf 127555966140476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412490009117514285188) (lf 1117018065000661092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545776) (lf 9371810776238875213870) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 9445732841830971326476) (lf 136904835916005) (lf 136904835916005)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 92369446043676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 860231) (lf 9371954894725486215220) (lf 860231) (lf 860231)) (node (lf 8255266859) (lf 936826793187688462) (lf 8255266859) (lf 8255266859))) (node (node (lf 95668115988614) (lf 3162463) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524526761) (lf 131954281152576) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 806234502782550030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419347121) (lf 8560226080294565445652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537319477261) (lf 15436636262) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 9150341751067296202780) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 103366106398780) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445854497302812360888) (lf 12616957994) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756967207516209176) (lf 1035935128759353396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 9150611973642008690728) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 6936696424625011425292) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023808625) (lf 13959544912) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 15637881001) (lf 131951999451166) (lf 15637881001) (lf 15637881001)) (node (lf 15906513101) (lf 8265105231896812109908) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091621) (lf 127552879132686) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 434227) (lf 126458870415456) (lf 434227) (lf 434227)) (node (lf 696345) (lf 990890334245060628) (lf 696345) (lf 696345)) (node (lf 2007267) (lf 8707655924293503942688) (lf 2007267) (lf 2007267))) (node (node (lf 12684861581) (lf 878307490923020316) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751533025091634) (lf 7822284264148849655836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144036915530088606) (lf 15570108467) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16846250171) (lf 1044949469739221034) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453062808) (lf 1116999922857476160) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738356162593) (lf 963875884916981824) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 936825693676060684) (lf 128108608643271) (lf 128108608643271)) (node (lf 116061638510497148659695712) (lf 17180917870) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 11342651527) (lf 3522869) (lf 11342651527) (lf 11342651527)) (node (lf 846773498580074636) (lf 15033794656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513271053890756686) (lf 9372026971011221946454) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826572574767) (lf 999877189984567310) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 139654620758136) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 936847139790258212) (lf 14967070931) (lf 14967070931)) (node (lf 8121131109) (lf 8707755003485306273824) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165847) (lf 1134999473396146216) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570810909) (lf 837764099965665320) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 108863664537670) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719085) (lf 8117504237917893689392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905424130211) (lf 1080981571400237142) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 1135039059036438640) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274537) (lf 127552744914956) (lf 7047274537) (lf 7047274537)) (node (lf 141304224686273) (lf 1153035862406971472) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 94568470126724) (lf 3162443) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 136351119769646) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785941) (lf 806222408020246540) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202545) (lf 103364025614356) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715631349909) (lf 3277185) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564851) (lf 8265096191712208519192) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 12013928496) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 103365099356196) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579343) (lf 878307492130979886) (lf 14966579343) (lf 14966579343)) (node (lf 139101174472861) (lf 7084387486198430908456) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 129754385465452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 8117459208518689669180) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1117019164512288870) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 9150539919346505515054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915945) (lf 81373390077966) (lf 136904835915945) (lf 136904835915945)) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 8486529190285791756334) (lf 1859779) (lf 1859779)) (node (lf 1117024664621465828) (lf 720654013087088654) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 104465350049934) (lf 123157382692916) (lf 104465350049934) (lf 104465350049934)) (node (lf 134154714497172) (lf 846775145632071692) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084186193) (lf 114359142055956) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12550660253) (lf 13087604776) (lf 12550660253) (lf 12550660253)) (node (lf 2023615) (lf 8855401009271242670104) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 990890336124108848) (lf 139103322218653) (lf 139103322218653)) (node (lf 2040055) (lf 127554355527716) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 1080971124630487086) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 9297996775047603634216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214430625952) (lf 7305550241306580729868) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358756543) (lf 114362497499206) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 116558702215196) (lf 97318121824421) (lf 97318121824421)) (node (lf 876611) (lf 8265096213702441074752) (lf 876611) (lf 876611)) (node (lf 68727060930661) (lf 7305703364793423233038) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1237139) (lf 3342687) (lf 1237139) (lf 1237139)) (node (lf 132504104607919) (lf 123159530176596) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167513) (lf 9530433550) (lf 5839167513) (lf 5839167513)) (node (lf 141303419117745) (lf 999880488519450644) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 51131384569877) (lf 16913031292) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622745) (lf 864785696924631068) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 13959299123) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 14764703786) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9372062974519473537064) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 8191075021639542636556) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023611969) (lf 14764851292) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 105564391079976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 9150593983432754987092) (lf 5436465223) (lf 5436465223)) (node (lf 130307497500845) (lf 8191246159524894654478) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (node (lf 991257) (lf 12013797408) (lf 991257) (lf 991257)) (node (lf 2023635) (lf 108862389141536) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 878300894658461736) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004373065261234) (lf 9150593952646429409308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 16577822828) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492541) (lf 122053173428266) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11208532131) (lf 1008922877850550356) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 1144019870012129344) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108013067185733798) (lf 96766418878476) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 141304359002305) (lf 9445723866517553774662) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92369178378372) (lf 3391803) (lf 92369178378372) (lf 92369178378372)) (node (lf 8707709976289488437388) (lf 16912842876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430988) (lf 9298276029010826690656) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332567638062) (lf 7305631310497920057364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429642899) (lf 3375485) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 774706007527112728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 1153019921904435236) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 9445669802431304302624) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829775) (lf 107214867365946) (lf 10805829775) (lf 10805829775)) (node (lf 106115557187741) (lf 6862972514117985091624) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010214945) (lf 135803645575248) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224522429) (lf 990888682427482160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905692598437) (lf 1080987063388209219) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 8412526041208705155118) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500738601) (lf 8707754992490189996044) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 1062970465721352284) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 11543969816) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 9371981913024715604014) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465768) (lf 7674584203072756809742) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9961593105864873598986) (lf 3227993) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376054855) (lf 16577036300) (lf 6376054855) (lf 6376054855)) (node (lf 70926084153393) (lf 129752305074196) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119859250970780) (lf 13087752250) (lf 119859250970780) (lf 119859250970780)) (node (lf 9076653869361316282518) (lf 8855464059666025971736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 135801498091568) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2039929) (lf 8117459195324550135844) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 878304193998700596) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 9298023796645367906344) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331)) (node (lf 1153061708849987774) (lf 129755660517446) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 131951865233436) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 9298167925027583557696) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517284) (lf 7305757407988951777294) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 46732801155093) (lf 3457381) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 139652204838996) (lf 132504104607913) (lf 132504104607913)) (node (lf 991319) (lf 1062947927880466446) (lf 991319) (lf 991319)) (node (lf 1153054011328954544) (lf 792721498568998944) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10805813397) (lf 954870333587488792) (lf 10805813397) (lf 10805813397)) (node (lf 16711688377) (lf 7822203199355556839452) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 14764703795) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 901162) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454621) (lf 1144021520219095098) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 1026916384095633454) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 7674584201973245181964) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889525345) (lf 14899069022) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 131952670539816) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 8117504219226196017166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6641530511650192507012) (lf 3309935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 131956831289446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255152219) (lf 1062947929088426016) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 127554087092256) (lf 2056371) (lf 2056371))) (node (node (lf 103914386137229) (lf 963877533915988008) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 8264898036627138740254) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 17181335680) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658288700) (lf 114361021104176) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894308389) (lf 1080980471888609364) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 1080981569856733270) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755045) (lf 7305757406889440149516) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358904033) (lf 8191345275000580702288) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 122891) (lf 3326269) (lf 122891) (lf 122891)) (node (lf 61026184060971) (lf 105564793733166) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698586323) (lf 9150666049822886068324) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 7674584206371291693076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516135) (lf 954857689203769368) (lf 516135) (lf 516135)) (node (lf 53332555767837) (lf 114361222430762) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114389) (lf 9445723845626832846880) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326807) (lf 126456924831846) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399599773) (lf 9371729708147047514152) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490641) (lf 120958292443228) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104127525053) (lf 114361826410556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229436549) (lf 1144037463741677664) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695649) (lf 8486367060699206123566) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161833) (lf 8707854071681992327180) (lf 7584161833) (lf 7584161833)) (node (lf 9482770506746634698944) (lf 1153043558988365918) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 8265006135112823734324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 846754799298101262) (lf 8255283307) (lf 8255283307))) (node (node (lf 10604372102) (lf 3277149) (lf 10604372102) (lf 10604372102)) (node (lf 1369155862660497448) (lf 138550948364346) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553951430) (lf 1153019920293822476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057856721) (lf 891794097462362132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888187405) (lf 15033172035) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 6641584557038233780252) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 16577429564) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 999889284612472868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756950164884652056) (lf 963877534721294388) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 7674512144379207122956) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841393) (lf 122059750096976) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1155205) (lf 3424553) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 105563719991326) (lf 15637749925) (lf 15637749925)) (node (lf 1925339) (lf 9372026958916594040896) (lf 1925339) (lf 1925339)) (node (lf 132507057873069) (lf 114358739402766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840616371656237074) (lf 3424615) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475564880040) (lf 138552827412566) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967253) (lf 806241100255068180) (lf 8120967253) (lf 8120967253)) (node (lf 111830139851395718072385586) (lf 7305703374689027883040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312397) (lf 1116999920173121560) (lf 10537312397) (lf 10537312397)) (node (lf 9150449853405299277976) (lf 7896017197248293535772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 14898937907) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114816747) (lf 999907975236206634) (lf 17114816747) (lf 17114816747))) (node (node (lf 8265006124671624773784) (lf 1026927930309902400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 1135006073687605300) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 9445471633052583362572) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926621089857) (lf 140753058660456) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 12886310976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 9150593984532266614870) (lf 6375989263) (lf 6375989263)) (node (lf 62129856929839) (lf 8707854072781503954958) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853203) (lf 11006828580) (lf 14832853203) (lf 14832853203)) (node (lf 9224480056518695862450) (lf 7674737335355692335136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414157133615890572) (lf 1080971124227833896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977629) (lf 8855473070163815612446) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 1044943977214443590) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180253) (lf 129754184122416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773348927598900822020) (lf 1008923977362178134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421857) (lf 1117018063457157220) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129454243881) (lf 114358605185036) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224751841) (lf 8560289163674697580624) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 147335430619140) (lf 3440961) (lf 147335430619140) (lf 147335430619140)) (node (lf 61026049810447) (lf 125356003328046) (lf 61026049810447) (lf 61026049810447)) (node (lf 8043744303020015894674) (lf 9298276037806919712880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 1044916484390076436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 1515687) (lf 1144008873553674264) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 129754385449002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549813) (lf 11006197796) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 136352529481848) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472885) (lf 9150395800859894513704) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 1062977067421630568) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526037914533249156) (lf 1135032463510175844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545760) (lf 8265096203806836424750) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659625) (lf 1062926485256241164) (lf 128108608659625) (lf 128108608659625)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929636) (lf 11544002588) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 860241) (lf 9372026952319524274228) (lf 860241) (lf 860241)) (node (lf 15906726115) (lf 990869989521440782) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 98415820488718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057660081) (lf 936830093736149012) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129505521677) (lf 16107044875) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 13288128563) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 891816085010481194) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357631641) (lf 1080971125033140276) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 9150620980841263448104) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 87970325725196) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 140751448047696) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 136350046027806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432077) (lf 8412679184486756958292) (lf 14027432077) (lf 14027432077)) (node (lf 132507057823917) (lf 129751902421006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321931657363) (lf 3244397) (lf 86321931657363) (lf 86321931657363)) (node (lf 483379) (lf 131956428636256) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 98416223698964) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 103364830920736) (lf 2007251) (lf 2007251))) (node (node (lf 14832345229) (lf 954848888547205148) (lf 14832345229) (lf 14832345229)) (node (lf 11585104750433446281258) (lf 8265096193911231774748) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843297) (lf 15570722920) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 114356591919146) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1335331) (lf 1135014321366990912) (lf 1335331) (lf 1335331)) (node (lf 70922862583857) (lf 1026926279700283456) (lf 70922862583857) (lf 70922862583857)) (node (lf 128108608413863) (lf 999876089398771724) (lf 128108608413863) (lf 128108608413863)) (node (lf 116061638510494949099438144) (lf 8707800060372300988486) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 11342651525) (lf 3359031) (lf 11342651525) (lf 11342651525)) (node (lf 1062952877965025444) (lf 15302230116) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 132506252353741) (lf 8855473106447699329120) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324271) (lf 9445777878926756741134) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 139654889193596) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846151899) (lf 990890335318802468) (lf 16846151899) (lf 16846151899)) (node (lf 8121131093) (lf 891800694532128800) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636831121423) (lf 1135014319756378152) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900736126696767516) (lf 864785697729937448) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010313249) (lf 135802974486598) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 8191291214212866113584) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413499043) (lf 1117010368419266646) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744801) (lf 1144046258291196016) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642341) (lf 129751768203276) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224555201) (lf 999920070938050652) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 112160656171140) (lf 3195211) (lf 112160656171140) (lf 112160656171140)) (node (lf 104465417232550) (lf 138550143057966) (lf 104465417232550) (lf 104465417232550)) (node (lf 134705007206549) (lf 806225706555179020) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 7305757411287486660628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393365) (lf 3309953) (lf 12416393365) (lf 12416393365)) (node (lf 1466535) (lf 8412670144302153367576) (lf 1466535) (lf 1466535)) (node (lf 139103322218715) (lf 16577331248) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298276040562678857908) (lf 108862657576996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966841503) (lf 954858784151855150) (lf 14966841503) (lf 14966841503)) (node (lf 103915996946589) (lf 7822257249148155150376) (lf 103915996946589) (lf 103915996946589)) (node (lf 1013431976714698912) (lf 1153051258992459884) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023726687) (lf 8191246184813662093372) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 3154452519) (lf 1135033563021803622) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 8855446057362144362542) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 7305577264003856629774) (lf 136905372803301) (lf 136905372803301)) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 9150611976940543574062) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 738668407033200654) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961448981879698046982) (lf 3211601) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 9395658764) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186161) (lf 120956211920916) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14698143891) (lf 1597612) (lf 14698143891) (lf 14698143891)) (node (lf 1368215) (lf 9150548914451132366872) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 999897535378866224) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089207) (lf 129753378816036) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749213) (lf 1116999921649516590) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 9371783751342576058408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 7674485122781442850828) (lf 6913040483) (lf 6913040483)) (node (lf 1153061709118619870) (lf 120959567364166) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1597587) (lf 3293473) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 117658213859356) (lf 11342766245) (lf 11342766245)) (node (lf 876635) (lf 9298122889031309770816) (lf 876635) (lf 876635)) (node (lf 13429788193594314408036) (lf 7674638246268285353998) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1728659) (lf 3514795) (lf 1728659) (lf 1728659)) (node (lf 106114751766697) (lf 125358553464916) (lf 106114751766697) (lf 106114751766697)) (node (lf 794711) (lf 16577052686) (lf 794711) (lf 794711)) (node (lf 1153054011597586608) (lf 1062930883302752276) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51131384569869) (lf 17047249022) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 963864888726962204) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 13960110160) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 14898937898) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454623) (lf 1008913531397734458) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 9372080988917983051816) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 720652913575460876) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590897) (lf 140752253354076) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3178801) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 116559507521576) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 9298167936022699835476) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 8707754993589701623822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466515) (lf 131956697071716) (lf 1466515) (lf 1466515)) (node (lf 12691900407449786155032) (lf 16577200160) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023603) (lf 114359947362336) (lf 2023603) (lf 2023603))) (node (node (lf 103914654638221) (lf 878304193193394216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 1466478) (lf 6510338129) (lf 6510338129)) (node (lf 70926889361469) (lf 140746079191082) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15235063971) (lf 1026937276360065108) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 1008922876307046484) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108012517094375590) (lf 7674638245168773726220) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304358969585) (lf 8707863110767084290118) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11275534470) (lf 3440955) (lf 11275534470) (lf 11275534470)) (node (lf 1433647) (lf 17047060606) (lf 1433647) (lf 1433647)) (node (lf 16107962577) (lf 9372063005305799114848) (lf 16107962577) (lf 16107962577)) (node (lf 110621361578709332299202606) (lf 7674566191972782178324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546503) (lf 3391869) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 6641584554839210524696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 98418102239274) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852564533) (lf 8191345248612301635616) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112095) (lf 107215270019136) (lf 12819112095) (lf 12819112095)) (node (lf 139101174472891) (lf 7084333443002902364200) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 1153035865829670992) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527069) (lf 999895881682239536) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229469349) (lf 1080987068958376032) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 8855247898978539700270) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258153) (lf 9445624755439914237964) (lf 7047258153) (lf 7047258153)) (node (lf 9482770506747171700960) (lf 9445795936206219739228) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 95667712540696) (lf 11745419399) (lf 11745419399)) (node (lf 126458200121538) (lf 9150666020136072118318) (lf 126458200121538) (lf 126458200121538)) (node (lf 1117024664621449384) (lf 8117306060842591354894) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 81605370723245044522893318) (lf 3178845) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (node (lf 47834326425623) (lf 990890333708189708) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129454063665) (lf 9933013012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250954386) (lf 13087801408) (lf 119859250954386) (lf 119859250954386)) (node (lf 1515577) (lf 9150666008041444212760) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 12616958003) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034793) (lf 8191345250811324891172) (lf 8658034793) (lf 8658034793))) (node (node (lf 53330676293661) (lf 878307492533633076) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 9371810772940340330536) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 6936642381429482881036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1148555360443547838) (lf 13288456262) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 11879653541) (lf 136349911810076) (lf 11879653541) (lf 11879653541)) (node (lf 1925325) (lf 9371954901322555981888) (lf 1925325) (lf 1925325)) (node (lf 1639378441600868452) (lf 8117414147233648443406) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544936) (lf 123159664394326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 712729) (lf 98415821045774) (lf 712729) (lf 712729)) (node (lf 9445818463007429755056) (lf 10737762336) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805813389) (lf 963877532842246168) (lf 10805813389) (lf 10805813389)) (node (lf 12416524441) (lf 8264925057125391384604) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 14765416540) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 17180917802) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454617) (lf 954870336271843392) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 1080959579624177710) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 8117306059743079727116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525313) (lf 140752387571806) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1630343) (lf 3326257) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 136350717116456) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 9150666041026793046100) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 936826795201265678) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822122132367603810436) (lf 3342703) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 136354877866086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 806241101328810020) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 129753110380576) (lf 1859795) (lf 1859795))) (node (node (lf 121506572181645) (lf 1008913530189774888) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 9297915704756752678942) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332689952801) (lf 17181892736) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768237) (lf 120958090969136) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528088969221) (lf 1117009268907638868) (lf 55528088969221) (lf 55528088969221)) (node (lf 96718788228421268288241696) (lf 1080987067414872160) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274597) (lf 8117414146134136815628) (lf 7047274597) (lf 7047274597)) (node (lf 141304358904001) (lf 8707854109065387671632) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 352267) (lf 3350935) (lf 352267) (lf 352267)) (node (lf 61026184060943) (lf 116559910174766) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 9298240002412830916708) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 792714901499232276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1008900884732313624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 120958292295722) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114357) (lf 999887085589217312) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282383) (lf 131952938975243) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 6862999535715749363752) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 1153042462899437660) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345131228) (lf 120958896275516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6641602578041397330052) (lf 1035953271707844708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 8855301942174068244526) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121032745) (lf 990868891218182156) (lf 8121032745) (lf 8121032745)) (node (lf 9482770504547611443392) (lf 1153051255569760364) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 123155503644696) (lf 31339370061861) (lf 31339370061861)) (node (lf 663623) (lf 8265096207105371308084) (lf 663623) (lf 663623)) (node (lf 7315742763) (lf 9529802766) (lf 7315742763) (lf 7315742763))) (node (node (lf 11678113926) (lf 3293533) (lf 11678113926) (lf 11678113926)) (node (lf 1369155863667154990) (lf 116561118134336) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 806225706689396750) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057856689) (lf 8117504222524730900500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 6862945485923151052828) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034719) (lf 990895284127760444) (lf 53332690034719) (lf 53332690034719)) (node (lf 141303956185273) (lf 11811553322) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756967207516225564) (lf 1008913530995081268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 8486529186987256873000) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 8117234002149041668108) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841377) (lf 127557308317776) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 117658348077086) (lf 12416589993) (lf 12416589993)) (node (lf 128657491853506) (lf 9298276011418640646208) (lf 128657491853506) (lf 128657491853506)) (node (lf 130307900350637) (lf 120955809267726) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 83418980840614172431630340) (lf 3457383) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080969475564863656) (lf 139652339056726) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510256153) (lf 12013699092) (lf 6510256153) (lf 6510256153)) (node (lf 2023669) (lf 7674638256163890004000) (lf 2023669) (lf 2023669))) (node (node (lf 12684861589) (lf 1135014318682636312) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 8264952078723155656732) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 14899634270) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816731) (lf 108859033698346) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008911880453079196) (lf 1035935129564659776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751483038) (lf 864793394579767354) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118798886) (lf 792710503452721164) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926620958785) (lf 15838593132) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 14228488276) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 9371954913417183887446) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 990869990729809934) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957885309060) (lf 3375481) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 139654083887216) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 16577232932) (lf 16846135515) (lf 16846135515)) (node (lf 2007157) (lf 8117459193125526880288) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1116999921246863400) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 783720904437121064) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 1112516664597741638) (lf 6510321697) (lf 6510321697)) (node (lf 139105067180221) (lf 11812061232) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 95119098552483) (lf 1026938375871692886) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744829) (lf 1144039661221429348) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121032807) (lf 120955675049996) (lf 8121032807) (lf 8121032807)) (node (lf 141304224751809) (lf 999913473868283984) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 147336437276682) (lf 3522881) (lf 147336437276682) (lf 147336437276682)) (node (lf 97318524477583) (lf 126455514972206) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 96766955749396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780631) (lf 3539327) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 8855220865286147522584) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 12013387818) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547861) (lf 990882084149346340) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966579351) (lf 138551552737404) (lf 14966579351) (lf 14966579351)) (node (lf 106115557073053) (lf 9297969753449839362088) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 135805256188008) (lf 141302345474209) (lf 141302345474209)) (node (lf 9335178535360133824700) (lf 12617367612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 1144039662764933220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 8412670156396781273134) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803303) (lf 9445795892225754628108) (lf 136905372803303) (lf 136905372803303)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440740) (lf 95667980976156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745551) (lf 8265006138411358617658) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 999877188910399502) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 138551351017536) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272597) (lf 806241099852414990) (lf 6510272597) (lf 6510272597)) (node (lf 141303419314385) (lf 8191345242015231868948) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51131384602653) (lf 16107044931) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639513) (lf 783720903631814684) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 13289021510) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 103361475477546) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677910173) (lf 1116999922052169780) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 9150666016837537234984) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 7305631306099873546252) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808577) (lf 122060555403356) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 139648580960286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906611405) (lf 9150548947436481200212) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 9530359822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516071190675) (lf 3260781) (lf 99516071190675) (lf 99516071190675)) (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (node (lf 991329) (lf 806234503990509600) (lf 991329) (lf 991329)) (node (lf 2007219) (lf 7305757417884556427296) (lf 2007219) (lf 2007219))) (node (node (lf 14832607389) (lf 1008892084880957468) (lf 14832607389) (lf 14832607389)) (node (lf 12819341499) (lf 8855392004271011168284) (lf 12819341499) (lf 12819341499)) (node (lf 6510338141) (lf 15570231400) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 999920069864292394) (lf 2072701) (lf 2072701))) (node (node (lf 2885984291) (lf 1144021520621748288) (lf 2885984291) (lf 2885984291)) (node (lf 35738222010401) (lf 1080969475228827712) (lf 35738222010401) (lf 35738222010401)) (node (lf 1108013067185963206) (lf 1062926485121482764) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 141304359002361) (lf 936857581526843462) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92369178378372) (lf 3424567) (lf 92369178378372) (lf 92369178378372)) (node (lf 1062946280693858444) (lf 15436447846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429430988) (lf 9150666047623862812768) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438291503) (lf 1062927584767868942) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 7822122132363240767512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827035) (lf 999897534573559844) (lf 1827035) (lf 1827035)) (node (lf 8121131061) (lf 8117504229121800667168) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 1144021519011135528) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126696718364) (lf 1026915284315570216) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838161) (lf 999913478498795600) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719037) (lf 936845486898937904) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436579) (lf 1135024766928781398) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171377) (lf 1135043457082949752) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161893) (lf 9396142092) (lf 7584161893) (lf 7584161893)) (node (lf 141303956250849) (lf 9445732885811436437596) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 112161729912964) (lf 3260747) (lf 112161729912964) (lf 112161729912964)) (node (lf 96768768655502) (lf 139649654702126) (lf 96768768655502) (lf 96768768655502)) (node (lf 134155184283858) (lf 806232303625043980) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186217) (lf 8117414150532183326740) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416458905) (lf 13087473688) (lf 12416458905) (lf 12416458905)) (node (lf 1466519) (lf 8855392002071987912728) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 891811144321777712) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 114360215797796) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 954870335063883822) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 7896044225443127574568) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 140749501890670) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634747966) (lf 8707755018878469062716) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6912548903) (lf 1117024662070427760) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 666610817558544398) (lf 132506789388457) (lf 132506789388457)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p37314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c210862b1172238441d817b09be025404c801f04ce044419b82411e3921360bd884d1b260f047e484211b3e18ac6ac8fbd087a137c04a8099003e008c088843707561cec1a24d9fa26622ea6c9c085226d213642681131b263afc6e68115023a39f47bd817b2261364e0bd81131bca367c08b84df20c2364a6f2c1130236049c0908ed722623992426c423084221347bf910d1b9921362108edb078221346f2862b229b22ec47188492299213676d83c1084601dc40088a3109a453614b913584ce450a885c04901353b6e2118edb2216367a401c86f10053f267e49134a28b055c8a251438092025a7e4d143088e11247e44825919620928a1c17b2285452e4248296a29320ec4708846a28f238c44851458ac2065a8a1c44b089244bc724514180a2126289fc70b093144f645f884309ed44ee2698536a267238c4249132a273134c2b48536a26f44bc7015135889638ca899c29704ce0262898c0a120d144be0248094a25b0284895c4df02153f1e210862b1f8d3b6e210862b1db544a687b8888a24f1c2c383853aa24b10b4891c70b0e0e14ca890c2fd0da2170288fc23300c9447616481f4a23715846ce51198ac23b223a9c7530ebe1b5288bc04f0825445610c903ca22743fc03a5111848e0aba887c749024e4436315910ba00a01da884c62b220f438444b510587ba0fb418651038856440616382c5005543fe802862aa1fb154c2b08ee6a1f7154c6f550f981de06440328215053143de451884ca1eb43d487b85470aa63f7a87bd0f51fa614fc7ec50f58a92157c2aa8fcca1e7110c04150f183d2104a877d0ed04560c32876c23b21d703f4032407380d600bc08a8072a1d3018c030832f0201439e0b5816f061943960ff8ff0a1c700bc03c90050c51438645188c0a1bf10d429a508381ca125a3c5c707075e420a171c7070f150776161836905ca0b8c01f81dd014200aa86ec7250e021e5432d877ea1b70b04061832505c9436634f8464a1af15ac2874883910610a286ac80310de222a869c3a907e51c76382871ca13f00bc03a47218e0a1c82477d09f11dd434640390cf91c622ea810c705204143361999020a197180c86250c987521f3c1fc433b857a0cea863c87111e323c447750c58e0a0cc438d50c386060fe2860c1ad07ed42fe2358498a17b226c470888490ef21dc43c88ec90ab237442a50bb815a0b3a431c8f110c542e62fc90b78412170a85ac59d0da942ce0568e8aa1634244167507d8e0a0cc483e50af8e0a180438d50ad8e0a41f2855c3a707f142a638283310dd2180c38d50a78c061fda849c6f12125429619483a9055a0fca42dc0c90a151fd63fa885a859f0aec16750a38e0e1cb43c350a185820dd419086f505c9427e47888d6906f234441b509d8c821dd284dc87511b7237446d50998de21dca174c2c105d1425e3968770a12b190413050938c761dc2848c85311b1423e0ca908d8ff6422e4718820a1131b243b750878dea1dca842c7f510ed22de46888b691a71c14375908505ea1c6a3fbc7050dde0c9c38d46b58fee234c35a50858b12170a429c8e910a5420e39c878a90bb1fdc42e82eea10321d441ac8dd106922c647888b0a0ff08442e2507d8dd21c6a83dc70707661e3283cc72d0ede093c3b9507785861c1c39c86d4a0eb0b0417142e785820b9a839cf550e863d3a19cc2bd067141c630b862a85031cb43c4427f84fe0c04140506f828a06ea836caf1096a2bb240ac8cb102941ae2358484a0d31364085477982ce058c08782c3068a1b0418642e185820b823bac7790d721dd258ccb1916e20d3c5bd506786360c545b850658e1603842358496a08b1c1437590428b631c1482245ab8e1208342c685c087f716ac35d85b087ef0fec17983f6a0c730bc63187b518cd31d66188c750f3231da830c0a10215417e0a0905d807601f21f5c3eb07b60c3282dc257088600f403f505986020fca82bc4410076053c03e5055865a1c82209c4010825414e38283310e41413682683030f191226194832f0371120624086bd0911414635c86cb08fd413e124807ea09b1c1c24b86cb0f0d412e10485c4a0870cc438f4b01a0862c04583849f161541260648484a08f0ccc390504586661c7a821caf91606128c57d4af9895212d457c5041842216242e0503f8dd61c6281ec031207701d481cc295206f1fec4718848a06b025404b806300c203a41d8832f03d108fe037823ea067238441d50318ffe210e46588948fe71fcc421502f81f20332816c69d08c920be451882ea0571d9c36a483d91c620f2814c26f0115409e0459007a00e20f2812c4df086d4006018900100eb01ac03a50238c3209b411f50218dd21c72045c06d0115407e010801b203b08e4031501b8ce218a280cc6170c51405e177885111e2217280ac3a50509404e1178062a02320ec47087f8a01f011c045500d846a018a060c3b50e5a0302805c7f9100b2384402500981ee0c32803c8e3100d401646088a31001400e21e807ea003074c3fe882d91aa20b2060c7070a5e1f0c3c540bd817a030401541e98e12082418641db83b607a40154fff865606a40804ffd872a06241e84ffb8e0e3fe610885c69fef08242e04afd896a130c2548afc987b172c2c3859895fb2bf461e8ff581c2125a7f9c31106920f327f8c5870b6d078e0eb81e30055) (ReplayFast.packedGroup 6 0x433638290cca1bb0e7c86e50b78e1242da85cc7092171420e239908285031c1c14050af866242ba83fc70920fd234e2f988d2a14b1f3c8525067863a419a823c705208d40fe382903ea0ab1c1482a50438e0a410a820c7092081412e384904a881f100420747878e0e1e1a3c7c7070f1d1e26383878888eb100c23a471f8e0a1c7a38dc7050e351c6638287188f1b1c1c3c642e585820b922e1c7090b853fe63848ff88b8f1c242e345bf8e1216fa7fbc7091fed170638485c08b8b1c242e2441588021052208c4010821163e202858e83930b140e44ff58e163fd224ac70b09291276385849c892f1c2c24b449b8e16126a890c6c7224142a63e990a8a08b180482251a39192227e465889ea343013c8cfc039202546762dd86d4a117135c845519b809e466607c9197806e0182049c0f91b4e08dc11490e7012606c28cac2770619233645188cca32701ac30b90e2a3231df43324093a1ce0f64150830d00a2024a317c5950c5d462e07c918aa31f0fa48c6c04b009a0c328c5d185019d461e3098664a30b007c02f51838882052476e40698472019e033801700d145be21c857308c943b63a484f683f300dc87641f183f2006c0f8516b8de21dda8aec323019944f60ba830ca26f110409e807ca117135436a4e0584760c32204d16f1c0a1022448d08b11213f2e307860d0b12171a7dfc7130fe13ef601c823503f138167028fbd08923f2a702c6710d123efa68cc4df02f638123fdc8e30ff5345e68b8d190619435e2b784609077100c21b44098812435c41d51279ede1d0c7bc50d7889e3dda7f4c9b3137e1e744dd4ef389a6142a204c83b08a2113c2048e3e868b0b0c27183449ccb005c72bc165012938160858dff803e02526e6c1652261102641d844f089a10247d64da58e9218aa6cfd037052d10268b88dcd081123062b78466881323042049171107611341438d9f0226369408d811f1cca37aa6d2c1131dce049c7328da49b3f102441d844f089a3fac41d844d089e10244608eef1b3e3f726d3c0491bf9367e2ab8c26918320ec226844f22e2102421c88c102263bbc08d81171be2417475248c1881245c441d844f08a211341438d9f0ae60fdc2b984211cb63bbc7f58fed07821d1431588c1114620048b98df120ae3a94078916a9b3f45748b84409a2e220ec22784510812369c2b38d9e9b4f37fc6cfc1131b4e367c702811f1cad369e7798eeb024e369a779c11b023e37ba6ffc1130872134c6ff850e9cbf25044b3828912c137fe26981131de6045c72f8caf1bfe0284834810f02fa4542779ce051cbf05ec86b4c278842107c3a4913c912b2a8454c879d1539108e2ae84f6881345c441d844f08a222548938e5f08a2113c21182871de60f048ad844f0a5a15b41fb87751fd2102461344238846397e0bd8e5e8847108c210817b230a362a779c17b1c0922ee17a827c912b45c441d844f08a2108420f9127230e22547028e5f1cae1d243159183117d225621e844f083e026413388951de63f948c4884911c6224489b87471fde15b423048958842107c8ad853d0ada3fa431588bb117e238c4658849112a13dc8c48eea9fd31d143a48fe8a3130f0414b5187a24e20ec2278451084610848978d8b1cbe46168878e56a307232c44a9136a24f457c8b850d789a6449c2b385370872119404c90d7076614243e08280916b237445a484f90de213a8c0c46b0da943ae11990eaa2ff1c5c186513da27a18aa8bec267066e026c00f8110a2f700840f95179804207ba8bbc17b225d45d6399810ea2e7108c03b5171907645be22784451f3545b621e8462a2d72844024912f006a45a606e90e8a2cf451c443512d82f644b28b2c8bb11c6221a41dc83b1ed5456e21e84609023238c408483b9f1a20ec8ad87491f0d458e18183f0a2b7456c41d91631f1a1d142b98f90a2c745748ad51618ffe20940cd515f8ace457621c8460a2a703c405944998a661c2c0748498902723544095141840a09f286bd1270a6a02542359140a17f0b0c1a24f7d89a6435a79bc049006a018a414c86f10513b6638590be9d2b04f42874e478782065a721c1330a1d380e882830d0e2e1fc26fec03700c937961308a5490773dac7018f3722b620ec6fe8de5087a417c22b8421083e3f2c7e18e950c5604947be4de5887a0a1c0a48de49bfb10f482f8421083e391c6fe862b117e232c44a91531db2390a8a9c43d22a5456e7e48f849db3049476c5159804e10da79bc83b1c66115c79b5157807203fc1198068a2ab10e48a9c57508c13cde1438261050e09fc79b826b14a145463998344a29f101436a4edd806a01f2701ce0310763b748998457229b09ac79b51378aae13da76ec3c11076108414b884911c622ec3158e4708ae3f2a701c83b1c06115c76e51339c3209b47244f7b825e3dea886cb8506922dda7e3c32b07e13e062a184f69eff40cc45c4f7d917e232c44a8ed89ef701f4216810a9db715e42324ed988f213e276bc171225d20ee41d8ebf82ca44ba73ec26114c137362b7846102e2025400f80990ade10b429b83b302220b0c39c8344907720ec6e68f7d08a63e02732c43d1bcb01f4040803d04b9373641d84211b9a20ec76c84531db937366e68fc70c56114c7e54dcd878245326cfc43d00fa005c6c9c17b0129213621e8095002e01f241dc84d1efe)) (q (ReplayFast.packedGroup 6 0x4c2e2698436a61300c403a4241866e0902977c12f25dd4c1e09e8080a60b218445c862aa09f00f482750dfa1be14cc1da8788a60720dc42b5295a52a4182980c4350c954bfe09992fd89b2142a97dc6ff21360f3297cc03b029e020a97bc4df25eb04d483052f3823a01e2978c4d9021d4bbe0b481b2a53f20f43fd806b0c2e21f403a84c9000a4a7c08752ed8852210c27952eb825a05a483052e98e0a181a91cc6510c961cbc91c52e78462092c15b511d82664472972c17101294a2e8ec84cb25154b8e3b085770a1e10d4323511d82d206da05bd11d016d4b861f782b6a5bf203444548319062230a96ec4d30a654b6e3b08508a5b306fc0e952d7a1aa01e296ac629200a01d2969d0d500e94b460c38296a59f201442352cd8ad2143a965c00d25414b262de830ca58f0c9408052c5900a4ad2961c4df03054b064068882a55f1be495751afa35e21ea935c26724d54afe85f873b086d48ae9158524a57b1234292522d889e48b295dd19502ff05fc04a52b9a1c221ea95bc61710c14ad6023845101114ace01d92b1826a01f2957c1eb20e94ab630b887ca557060489752a98a4a122c20852a784fe2cb2952c26f01194a8e13592a18c2e08fa94fc33704854a76087924d0215239e027841311ce1042814c45720514a6e3a1855d09f54a6618a86fea52f0c1c13e43af8e720ebc3c45295875a043a813d02723854a4e462874aa523094403f528f84ea477a946c15f0a8a4962945c84308514a268fb9253101a2262943c8cd10154a16024912f22d345a4030458d841a16340e452818092465457c9280a5070c34940c0fd1b4d49fe074849aa037184c80d4e058456381293ec45310c1465604a9195012d49ee19282e4902f205c44c527988f648ea93bc4a5032949d60bf8181061946561d8919488e711cc89f51f78a8a47da939c13924e30284087526f886e043c39d90bea4db134c284526b82ae026a934c6690c19077e0ef802aa27b186411f417982f244f2933d04902214996824853aa4c703f48c65261804207d292fc85d106608828a9c47922a54976803808ca4b7057c2a59259a4a6065492bc8251011495602c830ca4a711540af8088a4a30274088524f887e1d9c23e8510a49b0eb4437524b8886095c01e8082a493110c1288080902b20543ff52478b7a1052922c60d0c76182a914c6ef245147be01c91eea487028406681d90055490606686fb019d48fe873912ea47b15dc287523b8c3e48e630e86d4a46f033406792358df641d2919c571167948c60f781f30b4a0b928e1c619037e470a815c43f086e143c30f902aa45f422c36a861f086d48b630c887ca45721f444e5229864e1c7206bc02503e5034606b801901a1489e27086d4a44b10fc323883b8ece1d54845883b0da9488e0b291caa4430eac437521f8ff22014901521d82ae44ba90dd00b201d48663fd8078a42f01240ce816f02d6485657c805ea4271d6c36a48fb90021fe43f9880511f54846006808aa41f00c40df920d80f24044388520ba012019a904d203100e1fec03b5201806206fc9005207875e1ce43c750b58b4242d2902c5890b81480e135900e916f108411f42ef916e0bba900c07923ff404411f51fd812a014418651fb88d6125a8fcc03500fd404e01c8049202547de26584f4a01303fc80451d9899647628fac7f900f147ce3878c44a3e300f4124807aa3df08d402f51ed809e01828f5c005047d038e07180e7005547a64038088a3cf059c08791e5a17e21bc36591e38d7247862428510a3bf023c803823ea3bb007c03051db837e08fa8ecc53f09e9475e027802aa3ab1d0c343862aa3a709ac8e988070115474e41e806d0c2e09ac43e8015047d473e8e7823ea3a3463402f51cf908a220a8e6c3ef0371472e0969060a39308e48e3c0f900cd471611c82b4a38709d411f51c1809246628dfc05504ce026a8dec1c5005546ee091802f00f146e631591b7884e13da8a8c12d22a146d607b8af8a36711e427a51b195f2019a8d4c0f9235146be4668662a35b013c03151ab90be23d28d4c22f00cd469e01c822f00bd463e1ec918e9bfb03e46fe40fb81e603ec18651a580aa026a8a8c0a1019d43be03a90e58002022a871c61704d60902826c53720931ce41d790bea06b09bc8075023804a03327f9c61304de19927f8c00d011d37362d9841295f308a411b830c91fb015404a48fb8116003411f48e9806e43ba473c0492069238e03590e291c31c0c87248dd8df6412246ac707209923462618af8848701bc12148cb8e063fc22dcc7030b7116de38185b6848b01bc122424180de0902388c06f20451bfe37f87108f031c043c0477f8e021dfa19ec2bd06790236036808c859b0aec16642d185760b42043c06d010d023e036808e811301b404448a787223fca03bc06b00ed01e6035807890f304b46e6486f85864542434c87910d120e643c8838903721e440d485f91ba217a436c86f10d921164378844906321bc418481790de205a406c86f101921f6471887c9057238c4154819914e2062456c8d11159231647488e6915723a4455486591d22192451c8a311f921ae451886a9137232c47d488d91aa2232430c8e110c1220647088c490ff238444d442990fe10a243ec87d085121ee440842890c321ec21442ef90c20bba42fc85f05dd403e228806d201d) (q (ReplayFast.packedGroup 6 0x3e6471e844b27fe50465278f990cd2116c5278f99083a157ca088fb0a7ff4ffc71e5419a13e3a32a0bc03923594ffe4428805110e1fec5278f99282a377422593d500ea427c03380011d1a03e49ff8ecea82b293c7cc93d5006a018c0279413882e3e32a08c6a11f71503e077819aa81b11e45375167a2ce13daa05c03701f2017c020808902ae463c0d89409822601daa03c0731d1a4ffc7d19405823a01daa01c433005550063be8fb8a7ff494c0448fab02ae134c09c906082b3010c0ac8088a7fb151c7d553fb8142472c270906927f3490423f80cea2f7005c8bd53f79016233433253f1804216ac20953ed8c323caa527d3d5149e019a422c845119d4f8e2d985b5222e3e32527c6a30d4a4f545274ac98b1216fa527cfb91f62411c20d870f1f1a013c0318039149e0fec2f38ac8a7ab0aa49ea8ecf27da3e6435186a51f623ee49f88fa327c64f9c07c8ddd1d1a414c24081230aaa1c3c23c8b41988a06ac5a053f5914a203404453e39a8a350c9ea8ecf05464f8c71e822f1e0e4fc47d193ed1f321a8c7d882a927de4f9c6ee8fb7009e018401b8e8d23763cac40087f323854fce8e1901123754fc69f68f9927aa455476753ef88363e329f6c23927d710747d853e5910e116a9eac22f27ca3e6415682a9054608549f6804f27d61584783866908b6221c3fd93091bba00d403d813b1eea295452d83c51f721f645328357026a4f529f5c44b27d54fb611c8fb127ca3e6420c8f8ca7d7025c71e53e585520a8c35186a51f623edc9f28f8d209616d452f53e9a28638f29f3c03520054f9698e8e3d1f6e3ec4117804f07f6104c7fb86bb218a3cac13a8a750bc629ea9f1c049046e08a4873809aa07340e403b53e1900e1fec8dd53df828e093403d53dd88824f6e09e8edca7b315c47dc53d7814a058c08553d594a629049e9c32305c14f460a3807aa79f047c72353cd85b207ba9e5c13722594f2611381c503dd4f1e04f80f501a54f168188076a78709ac04553c1845e0ada9dfc5a50b3e1b529ded33123754eee4448885119a21fc293852302ae122c04d841504ce16cc33353b9834223f29dbc5b30ef6199a9dac5412767111c22d53b18892111c7d65301885a4c029d7c7490c2643fa9d6c1ff2757161c2dc53a986f21dd29d3c4490cde116a8acc4e3068245629d2c695274710ec23153a191ea1e0216dc1f303e2071c16d86d4a73f110c12c8080a73b10f4827539b823e151426590eca7331a2430b845b272f459431452a9899621fc402854524a6057c02092a8a70f0f249c353958b4619229c9c16511f94e46030841101c243a29c7c43b0ada1a6422f538d82e223f29c5c7630c914b6e269856925b513d627a8076a4ab10f476e524780b2491a02bc05724a94bf609e92fca71305ec08853878ac6066a168d30305a14e1685f810ea707100421b538180aa10421fac32b07e94dfe070913ea2b345640875261802e49829bec02503e948fe930805e977303c45094bb78d7e1adc91f4a0b941628840568a24976b17e42094bb38a5e2ec61da878c964b382c71e85951c752c8e220815301052c865918bb116420d245924bb196460d2c1a78bb296570b045dc8b2b176a0d4c5904b2396462ec41aa8bb696572ee41a8834f16552ee616182c117722ec41ad8b22a6e70b0c16093729f7f1d747df537b82960e2a9bcd37917862ed41a48bb8a6f34de45db835117654de61a6835717614db6064936c81b7037c06d802aa6ef112c045537582961d94286537382960f9c3b28388a6e316546ed536f859637ea845c59d21154db637d82e694b3296c52c84a914c54c6e392931b26d71d34585c8c511e52c1e1c9828903fa0882581cb0b26d62c0c25f8b06a6d713142608c549617129c25684af16154da6225808ca6cf011c228808ea5331b7c94c53658fea23b29b1c86311c94d8602b8412a6bf00fc0664b9f813e0332580c59519a5234614b92cf201d129658088d1173e12ac2528c44973f30fc25b8c5491a312f446884b1187517a62f48b9f0bda177c5cd4b9f8bd22e7c2f38c6c8bd317a42f785e317314d7623c934ea6b7184c2248860a6b31a2422d535791f601da9aac157091614a29a9c6710c554d4601a8060a69f048c8dd84f5a06213d29a6c04f08214ab6265844710f9144e03792ac8a1b14342168512a6970ec413e5349887a01f2043c2971092211c3fd880500ea00040435347841e0a0c1d883b30a6d4cb63fd8805265a01e29a2c0e701ba01829a1c03525214d060a9824d01014cfe03c933d9006233a87fd0ff00f14cee0999068a673137c0b48534a66f402490a51d988f247625a3c77d168d4cd607c803707b20f8c1f49237231a027c90a5333813609dc8045331a1aa116a8f3d1e702150b5607e82d501994cbe400880b00ea4cb60008088a657185c1214221862e0882948c44325214ca60f781f30bfa1fda328c78d0f0e0bcc35c871c8c9319242178650a64f08442e0508189be0432398c02b2202082c1864221844242041e8472f8e5e1cc421b5325873e1dfa991c4410292142a821c7ef0fda1ba482152d58062165496a5321887215d4232531f8e560cea98ec055012d4c6e392877ea6333b243a18ecea62f1f041d98280a62b0e5c1e753138d6e1b1424253118702436a171c72d05c54c3e34a930d8876117a7c0c4cb1f01) (ReplayFast.packedGroup 6 0x44bc9a59142a987168c0f954c184de40f2a5fc155143952f638e86bb0dd652ee2e38608a9730ccc38e54b7a84a4354a02518b806e462aa5ac5b518d152ce2b0940aa72300d40279390a96322144028887107a09ac96593c2a95f20b441f502d887640b2a56c0bf005513f627e8436a957039420a54a9899613daa53c4cf294b1ad4472874ca94710dc8a7c403229d44b609a912ca9431bb438c549f87fe132c2268860a5d7137c97552a988aa4aa297ec44125f9527641e92a0a7eb057c22a854509964fd2a4dc11101420552a4cc03b010522de13588b72785525e2b3845ea92b1a8c2335493834a0182a48c4cb24f9523e309866b0c5149660af9258a91b068c1fa522186de4882848d47521224a628dec0a10211016620080592379522e0708100a9131e343c583a90715521e393874ca90b1b8439386250e95520e37382cea4f71bec064927aa903080432c88caa8ff1b6c2f2947d863a1bfaa3dc3b1050950061ce9400a8f3200403a52fb862e17ac36f87b525f551de3019052a8eb1b7c1665473864251c637a9074a8df1f5c1969020a8db030c080546b845e07caa34c6e90e31519e0d782b6a8cb1c9c19d54638f3251863928780a0f31ba483c521582da05cc90a545f91e21dfaa2ec725072e214442987f511e221cc4768781079e15143a6545b8e9a231446c525d88ae49748e153f788ae4fdaa2cc7650a1d515e1838284a89b1cac3c0544b8df641aaa24c3230df2079c17354018e5614743c0471f8dde1c7a42fc043008a217a9f4c32705c91c7e193871ea76f0c9c3779074a50b15d428551738eda1932869c40108064dfa55dc9170055285e19687cb21a523a60b28dff1ef5021e6a18d45142e021c71e8049225e450c4748a4f87620184031934522d203f4102830c91d323a46ee80871c7a450c1338a4f1eaa285c7678abb1f720f24334802d006e3a3408a9003852e40dc03c48e9810e38f48a1912f0762012455d8a17149e350c6a280350d4e4a1479b934511d1021e5278f55142e3b3c55d8fb907924edc0428f2b04d6021c6ee8035087a01f4801944104fe29b2043ca4f1eaa3cac1358a171d9e2aec7dc83c90cd2021c14b815702be21244238fab0ff6201426f9173022604548308e8ca2e745cc872d0e500f14f8e3878abea7ab00dc0804abb9f6e293c7aa8abb04ce09bc9f44abba76e3edc34f8fb127c6293c9ea8fab0ada50045398abb264e410483f86bb157251342d8944aa8034edc9ea8fab0ada285c76784610872155c7d153d5942e3b3c2a593b70d3e500471e93d5268d5006a2493b71f6e1a7c7d893e3142e3b3c334815f011a202c40488cd113e198c213852509165004a2ad34d1f1950069db8fb70d3e3ec49f186692892285c767815f011a202c4668663084e5002a22c42d08c1285ea228fab1dae38f49db856f149e3d547db826f142e45542308fa3085a15547dc869f268e013c209944f28a2130425f84b3141e29ec53794538dda16c2a28c2110505513e3c281730a6d4d1e9f78fb0942f51147d58ed71c7a293c7aa8fb704de4edc2b78a7322aa11847d1842d268e285c07c8e8d090211e45524a17942e018425d803709022a92a26c067009e104c030820900720fec11e8ab90662512e2f18abea88b5114a24c4531f6d51169db91551f46132c29f8515149e3d543349445009e4f5420884131c7a122c2d98fb704de468c3be8fb90d3e15e4539932704221b3c1418303092d468e33391a30a45511e823905300cd51169db91551f46132c29f8a4f1eaa3e3475f8e3d008e50048148fb6a887106c7d85401891a4edc404889f0a46106c7d8869f28023eda9fad3f50a49229640688a4a8830ddc1fb543f8a8e116aa1ec08d28774b3c14b52bd89964af2a19c4791d194ff601c82d3046607ba9f6c03527a14ede7cc8a4f1eaa19a47db86a90d561124a1b804f27aa38f413793b71f464ff444488cd082616cc9f68662a8330a5418b8296a7fb19a4a1953b7949e3d549ea8e3d04de013c224866928763b3c8c18ddd287a116c9db87f926123c1c01c823500ca03e4a0c53b7949e3d549ea8e3d04de013c2248669100a22040468157276e4ff2a1ed1831bba4f5471e8887110a1fec40290eea877293c7aa93d51c7a09bc02784490cd2158422d8889110a2334402808d02ae057c7d593b7a2724edc209542182a65082a1cc13d010550dea098f98a86b049c03b54338aa6116aa18c2cb150950be0df87108ed71dac36a542b89a650aaa16c055082550ae2b38536a8534b3c14a5421807a5082a13c43d20bd50962ad845aa84700f4129807ea843094c041541f87720e3aa0ec7510da9506e02a88fd0822055c2458524a82b1f6c0dd5411864a0b82a05c0f1032943ae01c90eaa80f072401553d5a63a23f41d8815704ce01545278f550cd2350c20988e7042200b401a8037007237747468f0727aa019c10a903ca7ab293c7aa86691a86351407790091d9e045403c88010ffe43dc4128295052e065410c83c90ac23ec47dc869f1f31293e3348a4f1f324f5420b901300923e34783931d04ce104c7db8f2b0b6611249ffc619037e198c422823ea777015444493bb119a109c33053f7a7ee022a9eaca4f1f3238f422593d51a863514a0a8ddd2822221c44287fb100a4ffc7d191bb1d1a502c767811d00f20004a0353ff949e)))) (q (q (ReplayFast.packedGroup 6 0x49de24f9276816f00440de80b6a9531514a5455638eca558aaffc049201957f62b5913aabf704ccab455f9836e57de1d1836710dd39a609984d91cd157d6091874321fd05e60bc91a4abe70f240cd55f1880a071c01554ef8d0e53baaf7c4d9022157b637885ae91df23bc3bf55e188925782af5d0d5261157a6190830ca7a300f49e84e6580aa104c98e8211269523a673288e8abcf1cfc83855e5814611faaf1c613235d57863098662abbf055c47e53d184a64f42aeec1e101a1576e1368619037e473aaecc41311fa16f40b7816b2417381490552b780de4adaaebd0a103e91f163e28280abab059499d55d3891a2702ae8d27b05ca1bd428655cf8a8e2af2ae6c401263a23f40b790e70e620844ae5d0830829447e01c80ff223d5726102823cab8f0e941f955c58c265242448c7491121570e0ab9130804b00949af55c18c26113c43055bf8fca0fdaab8c0f12ae1212e412884aab7b0ea43c6458f838e163a93ec06f24f956ee6e69564ab730f04ad855b7842a07d2acfc03d2b3d4b3626992ccab6b0cdc1ae55b38c2618aa8dcc749023e46e2ad8c26d052d49c609a927085af132ca6640fd81fa0b5aad7c37d03e94a5e1819296ab5b22e400295aba0664a82ad4c3a706ee0fc2ad3c26d14f156961ab9090ab47029401555a185820b140fa559f84a6565aacec1e106460df4170559b8cfa2482accc03508823b7403f815304b944a68948294ab2f053403d559585820b1435f86d10b4e07d204fc03701ea027c06755938d2253baac8c233044e0c32122c3370489563e23e86d4ab1b04dc087558b81ba0c3216bc2d726bd56261d6838881db03d404f80ecab0f045c72355858c2e476aac1c179226156062a790fca59307e49648412aaff0eac13e55658c3255928dfc29702ae46fa6ffc17b1bfe0442448c19b112213ea982c6130ce24c12436c86d118555f600880b8a0d303740529068a8731104a1c557ba93e55e6447939aaaef02940885575827a55ce26c8510aae3045c0cd5109a7361d24884556fa19e2122ab6c0a1026e4d7aab5c13d2ad31364086522b89961514915552189be5482ab3c2d902014d2e47e934b263955961368662aac704fc2865561809200d4aafd12f149e450a9cbd3972765557608f854527362244723555b910222e2aacc11b032d49ce26c9272aaaf1574aaac3c5032d399e08d81211ccd554e02480392201077e0f681de81af006406b55518236049c76f417f80a205faaa7c3e3071d553621684350c993b06384870b00aa1052734c16502193986734812702463982734cec1024239a2761cec3024e3baaaa5c46b08fd478e0b2887909b204cc834810d003e029caa490bf10de478aaa4c27902de026aaa3d53b00cd4e3698e827904ee4e3402a953b0826104403387092a8b3fd436990089b4f03e46d35543849e55063b686489de315042ac8ef0aa7f54ec98e827904ee23f42008049006e54346d3910101fa4a04a8d953d8e121052a9dd31d04f223f40248239046e104c208912101d207a2473c401009244044735539849e45ca89ec1bf227948be21f922ea3ef04748fb553782ae14a293ec4cb0c3249f2a9ac69727294aee02492baaa670124a98c037203954be16082c3071954b616382c3021d54ae2a785651fbd54a609981651bfe41a2a93c0a1026e00fc16c80d4a44f138c91353b38a9e4ecaa92c8872769548e998807885a70b4c0f8552181420442a8fc6f920e947f687391fcaa3b160c287551b8e1603a418655198d721b242d65517870e04141c752e98e124ba2a8ac43f0eda052c7be5513910222128c8c453232131ce2da86730efa31caa88c6f10b59543e41681d4aa1b03d46d3550b8efa2b5aa84c0dd0201541e16c81f08cbb108432e53fb825a4feaa2ec79728b9490e01f9242a913428ca4452fb851e4bea877c44b21dd497613a925ca5c710fc971522d80de48b27f9c6711fe5443e035910ea9e3092ca785091862a4242a27c571289d0b5601b82d4a2df1a948b752e78d2e4b9aa68c44329a152361d3948ca903172ca4053c7806e4f1aa3ac31528e94f2601c93c8a8c70e5ca31544d873a51329d6c5d127594dd62bb9374a68311049a04081887a020298fc39d263d23862e888e0a5f3110497c542188825082a39c37528e554163ea90cca6db0c949b653118dea4c42a81c0e11db1420e3859082a15f1bac8575501918e1992a7fc619048553f656d8aa10f562b728b9c43f22e553ee1f182b6a01b00e480654f989b24e0aa78c2390d2e00e42d181f30c921d8401094f100c953de06e8182a9eb15bc8164e4389b2390aa79c1a5267553c6866860ea9df0f2414b54ed807208d42d18695261e019430785670ae63fd419994eb8d7a1c72a74c76d29ad539e3388662a9cb08d403345258996149285ec65b0a4d197626585410caa19749da90bd0a4d538e23b9151806e03e48a8546b807251aaa33c0690d4608e4a338466a9c3059c1ec81b68beb16242fa8ff6a9bf134c2b5850aa79b00fc9e654dd8ab2116a898c1392261536e3518462a8f31fcca3c54d98d0618a2a6bc4d9027e1442a6ac131067e059c08451b5a9aa01848da8062a9ab013402591b1a01246c2a69c16909be04c408554d184b201faa67c00b1042204405954cd8a9612342268524a99710eca64c69d08c5531e07c91a6a98b) (ReplayFast.packedGroup 6 0x3e2c7668fa91f4201ac1ff844f2d85296689795090656450c13c86230092098c15b86a514b2018a4b1c963039a25aab57c6cb0ee12ca62ca96ae94b3006400e96b704c644bca848333064a0cac8bb886d165215fc52c4b2984c610e426c8461165249bab5bcf7308363daab5acf971baa3b1c77f8e852c9f165408a96ae88e308e479b8470a66700cc08b9332a71b002c999c2cb016121b6070849a8ed758bc6ea44718ed621b42384bd1882e3e22436c3e3009255240b293332c9111c63b580492a9211c4311823900d2402413b82632d691dae23880490ed636a4436938d1b261a846f096b31baa36742b08dd90b061df420b8dd317a24c729c6c0491b2608e4b5e96b31baa36742b0866f1bb24e34b2783e52d6e3782b27c239056a099c89e8db8a71b40cc41e88b9118e58542c8938c90db36746d48d910c46372c08b82cb2d821a846f095b310da593ab60c0491b265acc6ea96c12c5f105c6e9476bad6611c4b68876b1dfe58bc74254ff837e53fab17d6b30c263b1c08a807910021fcc8a1967b1e451dae23896d12c5e11c433796b32d9a1a848bb84490b061dacb698ed31d964c743be854d17a309e414f878d17a15b3631196cd2da645dcb6056cd8cde184c08a807311c620042c888cd27195b0611c806711fa4e04b6680dd092e0ccc35e8588ad6f1df43c696a18b06318ab17ce630ac201d4a1bd0d5274d4e3611c80670cde5a84b1786088ed715843b5447188e2590c9c6943704721a5c03480492a92402413b96b688e35acc2388e8d1f323b3c6ee811500e61ffc41280f10ac206540ab841711fa3e320eac2cb03a911c6b60827708e15b5677e913d1e415b4e20b8ec4ada35b3c6c880331b515b3e018802f1cd55b3647e95092a8d565e1269596ad9700d402493e724aa450c897829b033a017ab64c84323b15b1e02491690135316e3be8c5aaa23101421584330c9a544432556c58072597ab61c48d24550d961b2815502155b0611c86972d42019a252c32d09495afea088066ad7b012413c809b074e0ad25afcbd316be17645ea56bb8c9a192430e85acad7305acae6564982ca5922b5bc0490136068c15a550d87de15dc0dd5283aa1a4a0ab23c24f2c8d5ad6024809b03460abab30c111021604c485f56478d365982b02c0f500c154ce3b6960488e308e434b860d0092018c00e80672a66025406e847102024e04b2356b3a28609dca65912f202654cc11c86a300ce5a8c23380dd2cda3f2c2c493810d7a5ac62968496ad5f184c33588e2ad5b5a9c03956ab822a5aa603c96a7a02244f2b52c7652c091dae99880728eb31d643b543658222042c1b2836d056d5a8e38287090d6e1b0cb1e552b8ab654aa7e6c55d1f992ca6282810526f12c9e99880749627098c157453196522c4c28d8b2688e3037434b810106560ccc15b860f0c6e191421b84710a62125ab50c04901360ad406e969f86560402b4ec47b0146033a65fccbf023a3372b4dd2c3021d5a661be80d2989b1c3c626563982d215bc0db422d845e45ec0f891a7059258e2112c22d044a0c32b4bc167067e57eab4ac3b1036d5a4e1b28110ad230c1c17a8100ad1f31143d38c42ad1b029c24247318e62083c186568b85625a1e17a9686ad134334a3781baad0f0bcc14247738dd21dca3bcc77902155a161848284ad0708e434b824f29f53e063a38f80ad03550c85f886f0c3e191a816c567205959fe246854918af1df462b538b849e4e2ab3ec4350a2158de2248e5aa66b03e4b1b9334a97b119c3068573297a3f2ab3dc26723b53bce2b38ef2acf30284b3bc12d019959d62d1961eace71d3c36a56718d8a11faaa0c6972a8159be0af92b4a4c700dc031926300cd59b61998100acd748a438e86eb03e959a63a887ec9ccf399c7b65667822a01e2b32c13720c1598e2b684668c1b1c24382860cacc30f9415b565f85820b140f7565d82ae4ad2b05d5052c15596e2b987ecacb3408438e86ed0a2149368989273249a55caa4bc439292d57a616095e8acaf49d48d25655a11a01e2b29c247279959461f282b0ac9f1d141e2835eac9b1dec44a879f0f4a2afab25c3ef0d424712b24c131036147d693e812723e9591e1998fcaac8b08c435082b6ab671d14ad9511187c64442b21c6a3225e01a40d28466ac831d0cad9563fa1c2585ab1ec5af0c1558ee42184f8a82f08c4a0b563981de02eab1bd18f234d189e309866d0c4d58d62ba84390a1d58ce027805eac63132c279562f84ce16ccaf0402585b20092b16c74315a958ae2168462ac530e241314025804a4f32b12c66d0c265892b13d22903e958963a2812121fd588e41e823eab6719b4ad95621824201e2b0fc2472a0d58361f1960cac3b1c1438387eeac371a94b07561986ae294ab0bc6130cde18aab0ac6130cde18a2b09c27511f723ec03a5611a44e0442b07c57908cd484603a88010ff21fcc4029211254141be07c906eac1b091c15b53af824e4ebab05c5890de2183a2c4c60f0c1a16242d7560988561192211c11d0e86108ab03c7010e061982b02c4d9027e143ab01c0372abd58067608055080200dc880955eaadb0b64ab6555f8092557a527ca4f225d436621c857321b155ce09c9572a4db10e42b3926ca78f0b240f740ed81da125435e846b013e4f1c0a19074ab9b012488f80391dae100476095532b99)) (q (ReplayFast.packedGroup 6 0x32f630c88fa9967105c68f4c978496597a63ed6ab18fa0b0c9394c7d85860b1c63e8c971966112ca9984d9022604440ab80770ff22014046827519795aae6518cb7191234bcb339597280a347c962d2c50ff15aa620b8d50aceb105c66c5669a68633eab33c2c3058e055c0af958d1a6d597e11796c4aa5f1db4a975643812633eab02c6d305fe125c9c051d7858a0b1c20091d6aba304f4a99559788020b14163803723ad37fe26f8dfeab1b137c088554984ea339aaa3c13f2a6554fe3729486aa770964879553389b254b291cc43f24721d9c324540780aa10049c08413210616f4a0355298b4248ba802d0052c290026004800f26b552d63508493092216ec2de94b4aa3702841a0958c95a3047c568550f8ea653363f887ed0e2e1e1418654b587d615a47df86d50f0659a22c5c58b0b8152a60ca852510fe207a7e9cfd30a8a3f62a0dc1191bad4e4e0e69614a11716848454ac9a0962b242d581f2a047408c9e652dd8076565a95dc2312ce94796220813d226e136400c810b021e0eb48f2489b913622fa958c3252ba14a0e0bd809aa42f1a6c90b52818ab64ef2934c43f2a65485e3b08648a3630cdc08851ab866e055c928517d837e56148be932aa32b159433c845aa26b37843be8dd8a02705eca9050118142563262bd6411f5d28ee56b8bb31475189e3a186268103093409d8080863b0c7410d4b99824a2b463a484fa90831cd431046c3a4fa223ca544093a026024a210c079107a001495043bf877e46aa203d65f04965652049c0931a96024c210840711d23232203c0930842101c6958ec11a462e6476b8d390472369c65c84712a5234ca210c093080e1b0c35b8049198e108464693430b5e21046958ec11a462b445ccc4191a812b466958cc70a9e14547608d230e0e1c2c11c92e90d4212342c18c571a9d10860498049084221066c98d388843024c2038d2b1d82348c66b87070d861adc38484211a8216b42da8675158a2b4456685950efa021c34d8d4e884300c411c92d30e0a1c2493493b2880f024c7608d2304ee590cb59427788363502049c4071a8e101c04982771f1e377ca9d8035235909de049840704ee09e69c98f8e84ef09dc049840700923c247c78ed1263a54fc79682671d1e01cc40087f90fe621fc8ed8421084e364c7d6854f283509de04984071e123e3c7cd8031263a54fc796826704ee3a3ca6595471f6e5614819827920121fe4b338ed0906320c43144093880e210474780932c0521062038f091082377c8088b991f35404679681bf26863edc01a80330092450c9f3901d04ce09347d995851eee165441f82cb2a1d2e6679681bf26863edc0248b991b263eb25ccc44500de185c1ff93dd1f4a132c89a91ce9083101c78488411d7e3b42420c11522863cb4897815704ce00cc03c88010ff21fcc43f91db084e45dca668fac88e3048c8dd96c90ffd101e024847119a6101c68f8401263a44046748267005a00d48ca8c88880f012420380372206450c674884125623222420c26719a600c48ca4407880e105c6934407996e334c17e86d1080e171c35f82ff0092450c4208c89268600d4b6593e71a8616bc80e829b053e34f402f966d173121068a18ce9225e055c13384070d9a0bec36982ff227a21043f9889f100246ec697916f1a9a1e2489f80ed1a6e159c96e40ed889e1df42a4848d0a51024e80880372a7e0124aa48da701262be411b921701d940460bf92bb05e64a02586c03100f1293e30c8db888e311c40248097006e012413b82792506581457c4471809211c4aa49143225e09dc0b591b08b8b2c347cb447188e200d40248a4f2d8d11c62e2901108e2532c6ee4471a022171423892d9a9963c1a238d0110b8a11c496c94cb296a450c13c8277225e021c1fd8f8d2a764e04aa385e90666546aa5ad4cb1f614b6623892d908363b3296cd14308e25b44133841b1e525aac74551958c3251e48ed501188e24044782841d1dfd404623891952d82465423890111bb610646e95011a32a11c4024809704ce5ab420c8e831d8a5b548088072a32b5b446ea8ec71d0a04548ca931d1e46099cb54519588e23e1487fc41b1f2d29662ef85ed25b11716b68862308e20fec0248a59046e54ec95d96bd2d6a450c89782670546465487f80dd0b8929662388a592d6a52d4b60d31d04ce1074b56cddb1d163c1476696ad1e5152d652c94b4ad7b19bc22496bd2d8258542ca84191df95b0633788c321c2200c44496c12766106476256c19d1237640398ecaad7b376c7458ecd1f5201cc2a79330a96b11c4b5a933d883a2c3620b8f8a94b311c48a1827714b2445c9c095470b8203843679177092d296652c80668b8b450c13b85c5225e055c1338b0d22ee4cf2586c5950cd631a4b6c8b0d0b6a03c4762533d9bb63a2c76696bd022a45bcb6094b4a1ff5b443098f051b523aa47358efd0cd6045422785b500f24cf43314b5f8b2a2d7a52cc47114b244bca848333064a0cac8a196d10c460fec8bb90fe973316543358b9918d2176463656bd8c265af2a5ac6132db252d403c88e3100216543f991db1e5152d66ed8dd326e252d2b6cce8b1d061654a5a56c18cd619b47da50ff82ae184cb608669053e545c39f96c32d9a43fc08a8ecd2daf106c76256cd9bb6106c6e956c39d16106c74156c188c617a421c96bd9bb6) (q (ReplayFast.packedGroup 6 0x32646448ca304d629a469e8419259e347c669803923ad29a614382fd05f609ec651826b058629ac1608a69089632646448cbd1a3e4824901834f100e34443fd93092b1932f68eb8d47005a32f266fc5b32ac9326653a84430582416c64c905f19a6344465b82cb192a04bc6978125144133660979248999b1afc36982c1058e11fc06a4cc1800a1c4265fc037205d2c2e26f82c3058e2c2a658c24b0462168c0f842c5858a0b0401f81f49933051c9cf4c95826654ca63fc48d122531f61358cf497572a3c542835115810abe14282ae961705a40884a7f8e2209b48a4829494eb29d46a18c7d14fe0b1416086891616334caa980390802347c5d5880121c2574411a81f50b2240646744bab94fe2c2c66995530862355403b81132a592c2e6aa8c7d14fe331434493090ff6221c9d98d37161601249414b0b9aaa4c2440087f304ce56146744a7f98fa32bc53f4a8b910e22143fd880521dd29fe63e8a7514fe1a2433e8d7a94ff2eac63e828714ea0bf417d827b14a2097c0e58261068e0b045348a79151632543c88a7f14e61f7c53d841d212129fe63f834718fa0a1c52882c314d60b0453482f10ab6153c64c8a6d06f2432453e8a7f2a7e2c2ca264c9998fe211c40288490ff62eac0c7818900ee4da463d4c95951631fc42487fb18fa0a1c17e82fb04f60bc41fc8a6d192a32c263fc847100a21243fd8bab18fe43bc64c4c95975631f41e4818f00ee3252658ca7518fa32c41e48ccd193232fc6604cb194ea31f46be8cb119f232fe22594b108b52a2e22c8c7d050e29d45d582fd05f609ec1608a6914a209841a3825f039629e4a0c82970d521aac2e48791212229ec3e987c70fbe29f453f8a730dca51741664a7598fa0b0454595a92b2e32fc40090f719b232bc14a8cdf14f2294453486930c7a09548908a7514ee07342e88ce0995f32bc136826f19393366545954719b232fc3fd88872b2e3314b338d6e99bf31f414382fb05e20fe465f87fb110e20043f990f72b2e2a2c66282c30582564c67c8d7f089244f46b78ce50eda09541c34cd9997e200487b9597151631f416182c10ec6590c34991212ba2337c14b829507720e1c12a942d19b1337e66f9597197e1fec44396430d2657448908cc518fa33bca128449285a356a66fd597197e1fec443964315161d8c66293b30ffe209440090f718fa0a1c17882c3058210fcb3a811319be0e1c1dc90c9052e5af48a2913899bf565c65f87fb110e590c34995d1198a4ecc40087f3151631f412a86352d8235cc6788cdf2d7a44f2b60c43f09a610dc2008d1ead7b35cc1368cf0aceb0b0c1608389259a0ee46b995b119e132fe5459547197d590eacb95a9198a31f43fd888714f2590c67794252ccf11246a34cef9ada09b4677564398fa331454595a92b2e1d8c40087f30ff6221c9d996430d7e1b4c21f84d30ad24b340a884850a11590e6b98cf104da44f45d7825519bd35be22d94250aca35baacbcc7d0cfa351a65fcd55151631f414380772612044c65f82552b2d35565d58c8899b3355410c8cd8aba3106469e55a985fa31f414382fb04f956361608d5119a54b3e34791149f7b4b3c1484caf995e09ac67b4a8b98fa331468883c117560a1c7de825b05f60bc41f882fd058a0b0401c958d04f62a2c53686430c8207d454d82350d1e33cc1358caaab1b31f466283c1058a0b0c16080392aa6263c4d28351137a190c32081f5137208d43478d3c9f7b344463e8cc5050e0bec17883f1078229526a8c2550b463ef2654c99d069226a25d5cce9198a31f414396432b5256346548c7d050e0becb2195a905e20fc414382fd05f609ec6698d111946095c1e08baa995331f414396432b525ab4b3a96bd195211146a18d1119461a241e0826b2cce50f2654cd5919521a2422594b1284a57446a856bd806a1b4435f82c50582094c0fb81ef046a169aad4c03505e20b0c16080492206440476e807f121a242c89795a9121e0d2466994231a21590e63e9643050e0bf417d96bd194609ec135958d198a0a1c17d82f107e234441e08a6cad7b331401a828705f60bc4024910129a20fc468896a98782243ab21c1cb2d5a00d463e8287198a350c68f8617088a590c651804922063b7403f813b04b9590e0df826b2cce011c8ef55ef86aa2dbaacbc2fb05e20b0c1608385071a1d8c1fc558d82764b0aa04d0072b092eae1358baa95170b0c1608a8395062a2c1a88a9ea65b4b3c8c44d53884e13e263ed643198a31f46a98ca29ae3221c99688849aa7354c6b887f928124b0a940c11b00ed35c622588051ae24a04ac68088a5034a04ac6c1572b194a069408d52ab1b0b0c16395eea503000416192c324e6044c03c87ff104a52cc65b4d719966350c6a9844b1a5e565c65b92810cde351a6a9cc892d5200d48eb8d53008e347a6a9c03523ae201422582c3058e022492981571ae256346a94d7188962014044815724a601b41ff8d70ad670924b2f4d7185860b1c08884c909be218467886171ae15aa6b598c890d9a1afc01a91d72586044c09a813b0eee5aa465b8d430ab6223c40f82c12cce34440ca874915a202b454456b5837e075601981d4ad67574464456ad806a475ab34c885274d54be0a8952ea5870bec17f82c3058e0424961952c98fb590c662966918fa328c6448ce91a8e112c01796ab84ea) (ReplayFast.packedGroup 6 0x19c5e3c235178d30de0348239035606945ec810a979b10b45e68e7719f633f407c919900ce0134025823b061a0ec48e54bcd95da15bc2bc8267179a3ebc744868701f2019c10a8235207a3c0a5e6cb5f15da11742b7857903b2099c265844d091a2f347488687186e019c4368ab0986f085411a903d1cd52f36576845d0ade15e40ec843b087a03e48cc80670082012411a8bc70d0e39048e98f2e978f4664025849b003e00dc07c8bcd160a09942628143161e48a40664b5f95da11742b7857903b210ec21c843d04ce374c7c38f8d1f223e245af84711d0603e48e480671e96085411a8687207a3bf25afcf911f0e511c7c5870f0cfe2c3c2408e8308f2313a587c0f923322c3c02584af09363162576c1b908cd0a8e0938b0c83732bb415181b900b62d7c677827e977f39dc23c8f4e96bf2bb415182051d7e09ea576cb5f0072018c0248aed04fd2e46ad781f295db2d7c01c801b172210ec0ec8439037203e4240829f186e51ac0f786f90b4e1b3c9bf8aed0966128425c8c5497232d7c35195ff04fd2d7e0dc80ff03b210ec2168bbf17222d7c34f8c3b0e3a2f1c7fc963c978f1b3c3648bc698771af435c8bc7a6fe31e42994b5f88760fec0ec907f17222efc5ec81b901ee03e43348439087a099c0438bc7046e30ec14f8c372d8611e47808b5f1f4130ee61d84791e023e8488a8f4e98773a2c73591151ced2f1e21c8481087610f42168c3b227e1af436585b1205e1a945e394d304c92f1e5e384bf179140be63c81690a6d31e61d98788987710b42998aed0f8e411a5c8cbbf087206e407c848103b210ec21e8087187641fc1fd96c3189211e463c8fa91e0616545c84c7988f214fc2388c4118eb4dc46d44c499f0e30fe20d8fa098771a8c75f827e986f1a8cb0d904695db2bb425384bf187d2f6e37890890b5d2f6600c801f00c5006e010801b00c52e465c885db18912f2e0918b28977f06e407f80f903b210ec21c843d085a099c10a805b040a0a8cae4869f11aa0a0c1d283b1076606dc29b81130cd2021cb688bbf1796377c6ec8d831ba637846c8844f0c2614fc265806d07fe1d0c23c92ec979719a403c87ff108640e47a891d91ced2efe7a78b21a072375a576cc3b095a311246accef04f908de6eb84791b2106e60dc8067054645020dcc3a5076206e20f1d4fd03c631d446a8aec83c71e6c3d18795186d076688b804f082210ec21c842b046e403401c915700c2018c88180f721e20e941d883b307562f2c2bc81ab0ade1174a2390831fea078c01586bd0d9607643b7838f1642299c7bc8bdb177d2f2e2168537264e12263678ff4846f08dc21e843b0912019c14d825e91ab1ed43cf88d495db1e6c3c98c3291ab1eac63c4489846e3afc88b82110e12013c208919b087610e421e80ff091223542bc856f205e55147fa83ab0d7a1b2c173876f2c5123561088467053e0a0c1d29694891306ac233829f04fd08de75f804f0822445c216823709120ec41d983ab11aa06ac29b8ff50d9e4c9ca33827e91ab013c216806100320442244c2371d7e445c108848903420674233806705460a0a244c2371d7e10e48cd8481009e104488b843b2d92019c2448579035a15bc22e8bd907f6511c57688d517952f66108823905052bb65768bc117b22f543d185df1f692bb625c84c515d9122623384890bf25722b64d11704221c24027841120122c2caa242a185420ca4ae34bcb979612e45f04bdb8f361e8c5e04bbf977e2f6c3cc8bdc846f10b411b83b10756043211bc42d2a5a4f5c75f911704221c24186900900ce08dc13d56c79ba6011c6c15429a852022aae4c2a32b915b162219670ad8300dc9fd4fbd84d63ef49e1540b8a96502ab5ec119251959de265935ca51347dc08e92891132000440192f2aa37138ca8d5675822a423c039523d8ec248f2b38c12f1db948461359210accf0004b21c1190016454aa4dd49b21012c8e12c8b22ac5b546432355f3900a40a2ae8c04f082617d403155a984da50141e48d9eab4b43dc14b55978c7a118aac9c13b1a3141760a6905cab1b364c0bd8dff00a655fc04c549d8c2619c46d2533b82d24ceaa2ec55f08b54e160bd8536a6071a1cb1651b98ab61a24a128887228e433c8dc51d5806a5342211d40510021ffc870884323aa109c21152db84d64754ab794eea49319f4224845aa36f10fc96d462d80ee20043ff90e1108646dc31642cf859e04ac40c8858a28b1f842fe871aa27b1eacad2502f835e0caca454d7f859a4c0c10f4d738bee1c6439086bb05ea17026b7c5fd207d319e24080a101fa356c6339051007246346b780c901ea0c34ac881c503ea00ac37b914e9adf12040509051248255b423f846d2709356e35b967098cf1b4c35f847e987311e47b74c2f985e30e461587a318cd30e63d087b9187130be3da87b30f3630ba6aac03f05b207da06fc0dd01be025269bc793153d33e6b268ac299e352744034cef812e0ec404a4ce5807248fa559c72b067129162ae95f2942b3eac7c6848d148a03e40338a15047612ec2628aa315663386376871c948b126c075919894872934522828d148532f620e8d3d282e32ca535c03714d5326601d905702823332535c2c1058e03e4b3b4a6994ea350c5348cfb19b233a46448c970126334c651803100ea20043f991c31a8d29a66748a751d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ade31986b7074e042419291bd05ca1be400c90a10a360894323807d04c2287228dc6b7074e18cc19281130a3606bc8de810088eb110c32342df8a8e43f2063c2df017e031c16094ad2be210c421990d308e92abe2a094b08d83044c840451b82261adc1d38b9d0c6649ec1928aaf05ca428495886bd0d8204240869081003210b403e8ff50a363dc46f581211d3d1b0608986c12de12abe31986b7074e2ada51fc4b515b128de21685368a372abc28d8a3f0a3228dab09cf791ee215347b64ab7822646f228dc51b0a3a2ada35bc325044a0fc4af486b72df952361d2820f2bd13ffe0e281f2954712e42568aa298d7115c3099612885f048c73d43f5885e59f2112c2252822030c1fa86b70c660b047ff83db18d53ffea4691bc98d72be4931422587ea1adc16f82c10c6631ac1ec822517b218cc1fa82df18d6068c7ff810898d73ffc049822f17b231ac08456ffa37a0b921fac3f5064a5bf6172863321b6068c8de4aaf95862abc2908a38adeb1c74a3787e30a195a6e38287070fcd0fd6b4d83f49737168c30743f58c66436c1fa832517360b92b79d6f3224e3dd2b79c7470e8a3e8ab4dc3db064a0b9405f90db0c66024cb4d4c6b874e5a6a23ac4750e7a1b525cec707075257a25cdc3a723792e5e0908e868bdf17bc2e785e70bc62e722f7c5ef0bae176c5cd45ef972e17bc635569bad360422319c325074618ccb7990748d8313c42778aa48c670e8c85f86330d721b0419282e505820fc411292628c5b1d243164633834606a4b7a83a320c210c431956fb874642fab7cc05301295bde05f80c724f652b455d891121a6127c48956f5864a0e8c17296f38d7242fab78ca31155613b456056efadc23d5c3378f4cadc31a243388f9aa95b031ca5656c1840e5b82952c72b10c623c4559826d2649457607c96c095db019c576915d254942f60af84cb0896156c4038887113a023485e9424a99f057c92d94cf281518ce2168632addb1c6481f86e90c8d52c622594b126b15bae41e851304da5ba600a92a0adcf057c58756e59eda3dcc20c8f6aadc70784ae04a27944e12a451456e1840600aab6fc6db0bba1bfab6ec7350f0d1676349859ca00b401403b56db8f0a0ec429b56d991fa0254028849aadab0cb4b2c56738dbe4a64949d29311b116762ce923b0eb61684324459d8c9619342d0859d2ce55b2e2ca8fa0ad931a5423156958d721882947c619251d58f6b1e8ecc983330641a48c2cacef06fc8e756698d9e1aec23f563d9d9e1654754440d8bf642da075d08300561034075849aa94719647d954858bce4bd60e68f04a57f0534a424633a17e0284271926e8a73137c97a927102fa508c95f44db8eaa18cc3b394a282ff05b40b9959082e315bc0b8817f013214e426d913ea6b74d6cb345579899643c4abc5629874e0fcab07c15f2815526621e90d688db11bc236810ea90b110c12c949889b71b2c26d8c790a6d14e629a853909ba31e243bc7af069a0f3443b9484abc34d8c19d55c1864651c2ad7c2c106460c32858c6df21624a62ac0c3cd2a8b426c94c4b6587260e445b25541a4a64b7c9d94e7f823a045473f523d887e48f2a9fc3512a7d54d61279540aa530614ac04ef18ab63bc2916c3ff24593fce22b8ff2a28b0cb48a2529581424a52559c39d15654e2e34d938a8a5b092ca9a447381d214b2072c0e508e5332653a8cc89ac329a46b051cf80de473a8d1c45323454eee22993ba85b7568416d5493976641ec04c44f58aae13d29b0d117087a00d423185f923594d4e050929518cd46ce2a991b2a4cb05a409784df24ca4202964c45500da2014430800f24a54a960338aed246e0784066521b8cde57828eec13524a9474e2b68f70a26b013c96451038c26114ca7350f187fe5702844c4171ed522de0008005116d41fe133964a99bf337ca165039809e403240ec59d2a51058640e8160a05f184c95c901a94ff19dc53f4c598e8615545604c3f87923de261dc61326a530de33b8bcd84de44525afc26f24352c86352857e961f115c9524b05881e4d848fd452d8a5a47ea57fc69f2c1d2bb600c91dc956344bc0249492942b03e40a181b083b32bb42bc8a1516be11740ec843b087210f4558841b1f6a3ec43368fb2956315e4a23856f1562120457f8b05164212347444ab1956212b45874aff8af2511c2b78c4f15fe106c2568fa11bb6048c5904bc78836376a582c479187d19fe33f8fb11f721a347aa4aff967e313c0d584c515fd19fe5828f530cfe3d62590d4471562106c7454b058d0e1a0c7da4ab1a332012c24d80f9161e13145824a1595da15bc2bc853d03b210ec21c843d156237747d18fab2cee28547464ab196be2bb422e856f0af2076421d8439087a10b45e68f9f1f4e12345588e87186e03e47a780670d0e2f1a558c43915da2f3422e842d0152120461d8ab1186e2efa558c42d08720764576845d179a10f45af856f1f3e12340548481187615e47d382670d0e2ac4054886d0936125403382f70d7a085411a82e7164202bc5434c3b8af23e9c61b8f4f0d0e2aa25e6cb5f15da15bc2bc853d087a2f3423c8c3b024611c47d7874318ab13ec44c8803237530ee6f08dd90e86132c226848d09e6223c43f8523226a377a5e6cb5f15da11742b7857903b210ec21e842d186e2f346f08dd91b223714343848d01f2) (ReplayFast.packedGroup 6 0x21d4372885505990d4e534862314ea0bf417d81cb1a22051c13e825f16ad0ce62e48a69067a0ce430b861319ed0cf616182c119b62c643f08b4f067a0d441a98b14867b0b0c1608b6f06b62c5a19cc5c90f220b0c160839106722dec5b78b170f9e1f843ed87e5170e2e0c5c28b810e4a1b7c94c84ef28b50ce61c885c914d229d43c886690672139c3e0886310ca0e641ce82931092433c41e862b067a2e2c3e78ba4867b1c9c84891db06791f063ed87c1263e2e3a432c39114ea0ce427385c914d2188c3c882c30582218c43283152532424446b88d910a6219c5ae8b8d07122dfa433c7910cd20f9c3e78d1b10ce2e9c5bf8b6090cf2acc952942f22920a4a432d4651745218e3c887e10f8e1f7c5c78b8910ca218c47244e78b921e44433886911b623b494c886517161f6c27348658f221f843ef8b6d1712154ca9f44e78f222e2c58d8ba30fca54fc2778b9286731e441608b71162a0f9c3e787e10fb61f9468d8b7916ea2ddc5b9895b0e560e7436c84ef06724d8c3a6439194ea06143c882c305820ee42738b6f072225645bb83890e4e346c4ad833910ca23cc43983cf20ce2dd43e387df16f22dcc2a3946292b70bf417d82c104da09f45b1495987221e443ec87c10fa62dcc5bc8b7506360f3c438886391e2151ca2644e78772172453a81850f220c445be8391079e21d443888db10c64a6427387c10fa64c7c5d244e794d20bf417d82f105fe0b0c16083891a36112427395331a2d139ea32895912b62c745d193050fbe139c5ca4b7f8dca0b340e5825c96fb0ee42e48a75030a0bf417d82f105fe0b0c1608b5b162e33b45c2838916fe2df468b4b7f87720b0c53a81850b9233b45c2831114d2188c3c8857717022dfc3e38b870a8e518c863931496ff15dc16182c107121e4436682fb17061fac848878f03963df4220826496fb0b0c53a82ff09de13c45c08b7d0fbe15c48fd8b83095a2dfa676c3110f221f043e98b871706551498a4cdb85860b0466d834b2bdd336e16182c1162a0d2458b4c21808e1144137942896db1f843e98b8c969f0d1c3c882fb05e20b0c16087cf0fb61f941f88ba7170a2ddc5d18b95069e4a6458e88d7033e23c4a008b4e96a70b0c1608b7106a22dea5a8c2c3058244345a6c2c305820d341ab8b6e96971b3417e82fb05e21e24355862314d2358c6818d6704fa33b41368b4d16ae336c12a83f316963db25a6c66905fa0bec136942f04fa2d5c5b690330c82211c5b5879905252d2e1e18b669617406486893c295fb401c9bb4aa3a612334a54ac0392b2922de45b8074952729a46934a8f8bae27ca546c03d2b412a2616182c709924e221ebc62b1172527c5858d0686e72a241a48a94819309aca049202818f031c06483d701f251240d1837306c22f6408443d7818e0c94ab383d6947f3a346ee81151d9d28f620284330b5a16bc34988c487af4db41eb4a298e7a453a50bd6bb07f523ae26f9010918b10ac32685ae90370fd48b946c5874a0a941fc44838df216ba16ec6331b3a506c6c840c9818e0dc41eb936d01921bec16e832505821adc08083d520121b1424146b780721ada40ac61725b51b0601a807a8c6718cc74381151d9118ce08e81231cc5080e01782028a370e9c1d2910a87af031c1b883d714c612e452b439b845e0e6a1ebc6ef0e0a031c19282c10e3e1c741f383d7020257a4115926285bb0c9431981af0a36206c063837305ba5bd440a84d309aa3fd41b886c0903718cc0d792c6902b18cc0d780c706c20c9480881008dc71e4c98d46c19546298a35bc2271ffd18ce06383610c66068cafd4633818e0dcc1ba850d0a370c940648100873700e48bd8062867710ec23042258aaa14fc6f94207885610cc3274203824646ec40a80ba825709b481e40c7844a0c9428d830107e206bc063812b044e5042095c203040e5bda063c325044a146c18083f10352068c31980c7237a4282063c325044a146c18083f10352068c31980c70dde5bfa063c6b7018e18cc5498325044a146c18083f1035e18cc25a8a8e818f1adc19282250a360c041f881af018e0fcc3c881a30d8213c437183530e4e285c47588e511da236c431881b02560b9437c833b073612d45a6947f16a50e6e11283250a360c041f881a314790cee1cd833a82570614054812a8d830c94112851b06020fc40d78ac1147e1ade93d8aab064a089428d830107e206bc93d8aa5018e0c94112851b06020fcc3c883f10352068c319927b09de1adc5a88c2107360d4c393833b10d246f447682e50dae285a35bc0c709de0c94112851b06020fcc3c883f103460c24319927b0db21adc46285e501f20b9435e86f90d822bf2462c79109de1b64a3e88d9118a2a3450bc353290d1ade5a58b7d07360d4c39395e1290d031e06382250a360c9418083f1035206bc93d86b71451031e19282250a360c041f983f1035218cc93d86ef276e285c3f087d705ca1c7c0638609255e2872063c1c50612084c0634b9d8cb64c9235bc6b714492ade5188a330f2628ba35bc4b5145d146e35b83a70c660c9428d8435156d146e35b83a70c660c9428d842d156f2adc08645e39596178c56c451b864a146c55bc1a928d917be2e485c30bdd146e1128ab70a3606bcadf4a279d92153c7c9451b8c661adc1d38109237a4204841832505ca1bbc28d8a27145d)) (q (ReplayFast.packedGroup 6 0x22e44618805100640a40008074963715049de4b1982722c5e26c9131252a060a02cc0590b15028e051803f02a20b6423d80d4962b4d140c14b01886a493c93c4ae7806a03aa559c45504de1df43334aa38b6a2a5613693fe951b09bc34488b9118643840048881109e22247f982970f4a4e9a06dc0db02012a2630b8da494ef0f943f44a598cd64b5250dc8cd2321256e660807492b3286c516828f1445140e15d8395202e239227ec50309f923ce0d1950891db0cb438d47e3865a1f8c67043b18762562a472c6e506ae0b3246cc6ed297103ee16080c706e20c1c185941101f63f1a377c6ef27d122ce377832705cd22ae06d80c6910722b442b48698dda41aa168c6e7039a0b4410f4867adba428c326422d9026164411648658e92585a431c4490cf25372416c0350fc308e48d647db82a64e7a368c6d1009a012c90546d180c2018c11590088d8f13fc23f46bf8c26115c44145f184ea0bfe01888fa857333ec049829305fa0bec36385f10572468411787e11f960a1435f42b990c6322467d85f10126328c6a38cd30572350c21d8ce92d920bfa35fc467056a1f8c3ed42ffa38620fc41682750062115c69e9121222e347c2da8a5927fd0ae62f88d4705261b4435f86230b5e0bfc15c8d3d224219ac88b8c690b6a347a17fc6d10d7e16bc67d829305e20bfc11c858910ca119c03387db0af24f52432c2930da20bf411c91ad2975218e2f88cfb0126328c6a382930da21afc17e82fb05825acc9a196ad27ce47742d78cd31a86171c1268cb719d20a1468882cb04ea2f9415c82390c1117c66938a690c46351c3378cfb05261b4435f82c1197a17c42d78ac7150e0ae40e6823914991f8667d8c97045e2a52232c56f08c91b4e2d9921a8bdf2a242658d5e8b5316d49ff44078ba62482152c1a701290a4e149809305490e762d993fe854b351c14986d10d9a1afc17d82f1073a1a8c34e86a522421e2438d84072cbe16a40438d4d05722f4c5eb8bd50cbe1e7c5d682a51779101e1ce82930d46448488b82f10d7e1a9438d82fb0d9a1e2434e8d47053e0aac2038cad1afa35d46ac85b50bde09d467a45ef97da30343cf8c0a880f0a4c1ce86a3080e1a7435f86d10b52351c3529121222e1b4c15482f10e360bf42f787e0880f0a4c154839d0d46101a3f0ccab04ea33ca369c29305520aac14f839d0d46448417d86cd0d4a1e2434e84070da21afc2d482b905e21afc38d8b6917d6301c6048c050f3e17646bc439d9a4e0a4c2f8839d1a8e29a430982930cd2322498492d50ff634f444386a1274e157c6a645f1997a334a203c039080d0d4e2a285248373450c0dc846085270bf414982fb04fa450a15ccb011a790a4e67d86d319460a4c17e86d10b8e448434a85f10b660ae433496ad06a61f846bd8c7d19c6115c9ff8cf48fc319a46a3826f08ae184c33188c70ff62a8c64447db8d7e0bc438e46d3a22e347c1c882fb05fa0a0c88b86d305fe29dc89f840b14e11f3ea1787f3101640d23e0c25f14a11ca60ff8d7e872332bc6859549193d0ae615c8669072113be310938289cf09bc22b942887af1e4c3cb8bfe8723445c10a8cfb1a8e328c6108d1e857317e489042938526349a14cc6410f2626f2149c2930cd229a431186a9042a08d46a38a75073a3afc67d8ca319a6530464442938cd20a4c67d82991a4e29a431186ab0f22351c53a82b91dae581465942b994d20bf417d82b905060e4465180098892184c45c88812c0e230c427880504de3fcc814808d052e50641cb80090a3e217c39493a0872329a415c96152c2e16441a9839d0722427c40087f921ee23343f983cf193650bc64e43cf8892184cb03880504de3fcc814808d052e506439283970012147c42f93a0873b5ab4659439194d2188c1608c7b04de32049c9838584be2ea21a9c0392b410cf62c388b31156166a162c0472be50a666938669052633ec14c8c9514e90a6665b8a7505fa0bec17882ff05320b1419e81130286346c68b8c850aa601dc86a9248867b29d419cc2c1058e32fa162ca7502820cf214cca75053232645348d6d1926443c30b8cf6853329a4311834714ea0b0419c8c99191e0a6408990050b220b1466e8265039a294a14cc6cd0d7e0d1c3bb829904ca2caa19cca690c261b3435f8623068e1ddc887833905322cac132833d8076333219cca750282322214cc03f19990a4e33482fd05f60b0c1608b4b0526342c6818a7514d2184c14c8f4926e60f9c682833907120e1439f96171172230c8198803067a094c13e8ce7199e01bc8e183d7193e4c7467f433d9a0629d464191bb14d632d219ccf49026229d214cc2931a0629a431186a90b922d2c36686bf068e0cf414c83391a0a1ddc3a483908673340c534862314ea05241304293969619a436686bf0582349c53a8a690c461aa42e4833906a60d1c14981cb053209940a481410eee2d441c88b530e921f843f281a919760b2c5ba8b7309862b9a1c8cb5116da2d3c5c6429985860b045ad8b5906920d445ae8b6d169d0a4e6a3811314d229d43098299072232241a386230d9a1afc0a4877716a20a4c42490cf1b4a18a466e859115190a6653480771002438487b862b169a0a621a9c3530733351c1c8c26d19d10d4e688835314ea06143c882fd05f60f9c13e82c305822d9c5ab8b6516c60c441c183cf16d6) (q (ReplayFast.packedGroup 6 0x41248438965133939fe9db86e9133a453c39989649cc30a9ca398955039a26726f5c23916ad373e6be8a0113fe1eac4dc49ab80460a7404b49a9935227a44f587a713cd26a64d48a010f6628124d4c7ad0f5227fa4b2c0cb069225944d487a30f6a26b483c89aa9b473634501879f13fd366e4cb87a51345365e4bc89730f3625d26c6cd8d0f461ed45034d8f9b1e1e8c3d78a089b1f280c3cc8a009b1b26fc3cd89ba9afb35f44de87a7137535f63da87af140935e63da89e89a9b248c3d389249a0f10c40138113021d33a6a88872d277d339e2288bac8197032c48349998806100449184c3095223fc9bf89128bdb17b480040cb9a0e339c4cc8de108023e446bc81570196390467492b51eb2201c12387fb26123c2a065cd4d003a353c065955e9af3341c6bc836d1af7009c21881108a7710c4869853a9af3341c67389009aeb105c7ce4ce7933237846a780cb1da63534215811d022a35d47d38e91229e339c23e94d699d310047c8899919d237826bac4330856044c8ac4d5f8b9210146ba89530bc217ac4f78d5f13f535d620285d30baa172c4ab8d5f12a1359e2e985d512ad357e3758c929a0f341c6af8d751eb224846b38d07080a100435185bf12363ed42da8fba9aeb032c14383f71ef25aa47694d6788023e426b1c2090b8d357e3348cfe9ab3246c32b89269a871bd40fa4d0b8862009c49d835b253a26f2682c501018a12025abc023003a018a4cccd05003a008c7ce925527ce342c7ac91dd273a4a44126901d1d223c2c1fd8fb91ef23ed4165859513322d5cace805e9a1734147ce925501964f9c14394411da6350c4878e9107823de40a98d0b1f4d350e68291dd1f39346e215801d00fe0ddc03e4d1792160d244864cbd88621ae465e4d0b890211e448840cb8196341e7ce8d058802105c7c84cf7883a3ed2673c405080635346a787588197100c2008ce719da15d42b784951a0e3414240847f1bce37cc67b80cb0de612340a181ad132a277c7bc83571361341e201840119da15bc24a857519ce3e446f08fa71f5e509c2468e9108f22702682d42723061202681c9c5139e24b62018401098612a4496937f1381339e6738ced035633ce00e802300c133b6215846099d348247974ce7886200740138ce71ef233b4b1a857519d233cc07c80cd06ea41ba676c90119ce3de40138cf729a633cc7488403080212540918fdf1f8a33b4ae94cff8856118a67bc01d0806009c67ac0f927f133ce218840309021214379963499db11dc7d38ce9886210ac9424ce79202049c7d380270862043ca96842b2c6a15d4399850b0de6353c8a74ce3809e012c89f4cdd85ee430a66dc1211619333e35e96ae998315ac8374cbf826205a48404cbd887e1b2c3aa91e09977495c7234cb58a12032c2874cb381a257940664caf88761a6476d4cad807e0b6412a814320450b1e16380a7277d0b9617a82e5279132ae2388fa698fb1a2c7ac486198fa218408d811f022e365a64fcf57193b2e9471f4c9b94c229041458a50992b16ac90281f4819f034c06793b6992716b412585a6991f19c4273826f000240ea642c6410fa61dd25cac32f1729320e39686e90f7e1dc2156c329055a4322176c28f04360bb41e84c81877219a41478a42801319c4004961698fb39844308d8d024a368a63dc7330eed2f2683684b709862f22634c2f305ea0bc417c82f7266d30f64c487ab130d08ce119803900ce006c19281ee90c330f473f88611b9d30f67308d9a9843012cad14c0d89be4e12605d1eb00e9220e16688831879302607496b0980f190c8b54c0586fe5b8a5f6c1e127a52bb601b8aec97d706a47e343f186520a9c1f84be586420dc41f848e186360f4484d96de8b731bac8a24599862e161c0ff81cd0dce0b344288857116222b441b88e10b7216645a88613089e461caad862a97c7134c2874be1888e50fa5efc445008e3ef25ebc6ed11d92f56196871c97a70c841b883f2978b1c24108830c90c3046408f8d8e8cab185c03788010ff21fccb7488608ca7132c225806d0ab642f495686550ca6229604688a50a4d2f0e1c981fd062e497a5decfa32d963c025d6c26b2422185c0028001047e401c9e14ba99ea609ac7944ba7a2860814a624ba584d609bc7964b699e9e3c949048e3696cf2da45b34ba390024c225cac20507612e4e12a864890371db440d4b8f837a56da5c6cb0107e9206e8b98b0110352e2e2a98b2788962c9a5c4cc5f18c21eac6144b878aee1a843f84b858aee51625bdd23d0d262dea2d8c6ed0b6206ea5c1c6850896157c5934b81a6624c225bfc4470a9a2df603a90d526b12dee84592e296f3231c8c841b98372119a5bbc8050c262184007902896eb09ac81e4b738e161c242074b7180ea2dbe805902896db1d8c349864896d70bdc179818296d32da45e1879317812da63cf879917bd2d9e5f18bc50f562f82067d699019d2d96190832903e92d8e3ab8255040d2d8618a90b096bb1bcc23f4b5b8e9e1d6c8a747578eae1da48a74b598dea0b9218ec1fd05160c72465c2010cbe232a5abc0c328212d4e1d3818296a307f4144821a969f0f0c14b4b4d8efa464433384270b66148c245840e9697132c22992ec96570944879439b845e0e6c00d806703de1be486d4b1d8c26112c13a88fb000a000457e92a094b3184c52c4803a036) (ReplayFast.packedGroup 6 0x1e7c4b4897920920304088437b82560a8436f85a3019610cc215837b20920b0c065843308561014014801d10de1ccc182883b229e421c37481f70c82170a36fc2a102560a7406586df0b4610cc21586fd0c965b8c4a8496d92ca3d241e48ebc92cb0f0c1e28eb292a3243c4908909121a242c14683491e911bf632089068dbf168c219842b06f7191c3018d9682570a8414e89050256081c1bd83f7046a10ac011825b1dba06a49a8437b85422414095820706eb10c40138ce8855b0d8c0874207886610ac32685ff040d04ae482832905420a740658029003a0ab41f9837b06ea0de4a9d86df0cd20a4c31d875703ee33f46a58cd7191a04ac67546df8baa188c2158e610eae118c54945d5886610ac30186010c950ab614e8023074a0ea41d3809b055a51bc06585c39242248c3cd8926861f0b2c4cb42ad880a100432090b912da25e44b0865f193d0a8606582a1055a170c2ea83b9065a0ca41878ba912b917560658dcf1db625544a487af12b9170e15682a1053e0a747a98d3d1a82032c3ab8f73078626ac187c955065226e2156c29f053a3d4c69e8d4101960ab418787570c823dcc1e18966861f0ab418782070b8642bc4b245c3819624944b3832f8f56248a187c2ad05420c3c17b85c3053e0a747a986230196100431e85d506620c8c1978e7f0dfa28144de89f5134224dc36f83c30b0e165c45787f5217627442588ed913bd1bf615082ad0c7a175419880cb0dfa24ec4dd87a9136524ee3d587b113d11bf606582ad054218f42ea8331065e24ec191829f053a3d4c37e8950927724d43d5892a8dfb101420183c30e8e26ec4c78fa10f260d6c1a889bf1276269428086fd20ed254606582ad0b860a8431e85d5066239fc1918669053e0a747a986231ee6095412c8f051e52376c5ba8e3b12a226d42c3898f13760c3c17b84010dca165c45787f5217626bc2588ed91361254614f829d1ea6032c00e83c915623b322eac2a1061e170c14f829d1ea6188c0658953192625244ae89510fee0ccc1e185870dc225144948597294222bc4a587f521750ab6150832912090a862e1829f053a3d4c69e8d4101960ab43ab8f7307861754320894112ce25b415090a51f66258432f89788bab032c14f829d1ea634f46a087571ee60f0c2ea89b9135719ec7d945d5853a10c40139016855b170c14f829d1ea6032c219842b055a3f1c32686471352373c4d583010baa32724d5c29d0862009c1fc81ad1313069c08543418046025a156c905053e0a747a98d3d1a82032c15689890682401c1e18f7304aa2d8c4d58b6693130a7414f8fb3055a3d4c06595c9228651dc71d826f1312262c3c9898686830a7c14e8431004e0d0480bc3f3074e0e8c08843419a7a3504219843108062d8c9df83410e79401e06589bf137a1e4c39089ba855b0a7c7d9829d1ea6032c80590071d9a0ab41e4902312f5401e14e900b053e3ecc7a99017200d408e1368f28a02f009c85294d32b79402e1d99140a00f008c805826f200d402e06587211abd32764a98023074a0ea41d3894312be026c32f8c9c97531e9c4ab45c3880a100485b85c30422250c14f829d00462ea4803c0971c753f1617a9058853f0a7c7dec5c9123616fe20284010b7d37ae4ae879912bd359e29584948bbb27ec2ee89ee99d30d8c1fec377021d0a7e065829d07fa1a3414f45d583ca08f21fec0cb07fa33a42ea870f13fd17666b385d913fd17562e48fc71db60cb44dc85d5129133a61fe85c9086610acb7683fd19d217342e589fe99d30ee414e80cb1bd633a276dc3311f8d33a62e4840313fe373c4f9868d1b1a190c67d8cfd19d137ae38780ca9b271c1c547c72d229d239618888e487fb364c1fe85cf8b9e2a3a1fed47707fa364e31e8d930b9225942ed8dea9d3f02b47354deb81961c3c4ab4d97924a248c3d5890e9b2742bc31e85b31db5357e61e897a853f10047ab85b51e950a7614e829f0c7a241a649ce9f12b925962028029003a4ca4153c6eb0b590a7e14e84011bd610142df829f054e27bc64982a912c9324e6f58401080a16fc14e829f054e25b24b2c5e712a50a7e0499001120e0a7c48442a7853a10cc21582a70c9e0aa41fec5cf0bb62542153c29d0c82173c4b5429d850e37ac7de82b9080210142df80cb086610ac649829d0c964894323824b04a20a9c1fe896513e217342e889ff20fa25524b2c5cb1abe174c83e89f287fb032c649828705723dcc7d98f291e0a3e846ed8965024e1964b538b0c854f10cc21582871bd63ef415c829d0c96094412586470196324c2029225080216fc1fe802313f227bc1538f731f663ca47828fa11bb600c409391f5161a3ea440087f32386364c71d42a79abe177483e89fa853b10cc21580cb1bd60a743268c931f7a3f141534c93880210142df8d231a82352c2da867313f10a9e6f580cb053a544415389ab805200743fb90af03dd0a9e0658deb1b2e0a7620084050b7e324c32186eb1b9e0a7415389ab1fbe40046af89ff13f217662ec8954a0033ecc79482751c753f7e4c289870f4e262214ec4330856193414e8dce9f8f10cc21590ad0e361bac3234fc5886610ac202883b0e5a42627dec24f120d39fe73f89fc9db725d42eb896c9d3f25243d589569cff27ec3d589b69cc31c1c6cb4965819627c473089b91cfe27fc3cf8a030e5a)))) (q (q (ReplayFast.packedGroup 6 0x1e4c4f543718f3a1ea4504430f940a281c3cb89e8854b008c15242fb80464b94ade421d8542088c14980d90136085414e84050802190431d821d28e6258c66b87571f8a171c30542ebab623bd2150c2230526036414e8705065a0a8432087572b8e0d041bd896085430364196829d0862009c80b802701b2088c2dc84330856193c1b1843107f90a6613f837b1211088e06c84330856088c32385a117aa10cc21582230c8e168406c8171053a032c20189a905420bec14c830f21690a66175829885f7036404d8215053a007401182fb07f206bc02f430f860a0c246758d4b04fa09b47ef42eb886610ac326836306ee0dc406589a90862007420180270e7a0ea41fc81af019a32f42438d4d13fe24cc25e89cc854310cc215864d01b20a7417c82f1229e0a641bb91588533032c4d48431004e0fdc86089888447241c06c946f053a03641bc8fc50136085432184050802171c303421d80520074a6140d981b2243a103c22305d608720b8c29d053e05c206cc29f053a03640b8cf5302e24e947a64171880204ae20b8f4a81b304ac06580d9124a1e6449340d981360a3c490877b02e2026c14780cb078604ac14f82070bee17f406c87b113fa27d42cc922913410366095892502e2026c09582070bfa17dc06583bd05120c5c14f86230806100414c898113c6278463c870303fe1b842c387230e72165c4d388a9057a22c442e86b5275a0364247913f13a90a6604d8289053a2ecc011809504fe2422103c0cb065e24920b8c0cb0792026c144812b07720a7c14e8ecd02e2081c6af8dcf07661e34356856f050324ec50287b713d5081e3fb904712161fdca50829f003a009c0698e8b122202b447f4171853e032c1e18f7301360a3c095801d004e363c14085c30fee05c43cc89a32942411c06989d3216624e20b8c977134218f412a92f513e904ae14f829d019604ac6a08d3d1ea61d5c1e18f728257026c14e80cb053204ac16086f502e2081c8a7872d07722542140c79f061e25e2103ccfd078634520b8c2c1077208541bf8757060a0c2467e827d1cbd04ae14c809b053a032c0b8812b040e1d5c67d83c91989081e67e83c9198d04ae10a801d00460194140876d0ed20d1c20180f908fe081c3ab812b05f60bf467d8479051209f44bf4207842a081a140c76d1a5e34cc3ab42078e1249120b8c09b042a0a740658433085610140b882071a2a3d2441d83c91d7a0a0407c8481025630e44884207813608541038299053a032c219842b080a25941e18cfd1df220ec7a784030aaa0a845ae801d0806009c20080d301aa4dfc0d589e91a060e4625189d485433d3c24082a11ced0a6604d90cd05310a8623c82cb13250a6610a8281803a008c0324207805200742d181f482e333ec1e18d10825739ec65b87568137081c04d86e90e0a0a64219842b080a00742018027204248a486682f1066224a43ab883b128a0e4423f89471296034c1a480ad1cf5026e103809b05421014200817102564c5c7fd860484f70a044e6412b81960a640b8812b1b1a09ec103864112ea1e7c4bc427b886610ac325830f13fd05c614c82070256032c31d8da3040e0a8414c809b053a188c065840308021c1c1d9872d05c642d417e8cfb152609ec1e4817119890a6609582a112920a642ea89bb08061004262892b26fe1dca14cc12b1292081c065864113720a6436f8d8c853304ac10389490c8226e404d80cb07660b8c14c86df13750a6620187b3136614ac4d884a3135e0a0637986c6840f026c09582a101960a0410383ad073226ec14c89bd20f61ea44d9852b0ee712b44d84399819604ac1508281075a35f41038399061e170e503879914090e6614e809b20160a0604d812b019625244ae8c931bd61ec44a78c7920f61ae429594b9129a12bc494409b82560a740658023050225244a1839912ba37ac3d8894f1766026a1ccc0cb053a04ac140894907321c144a186e90b8625543d1828d12be33ec54745c3850219044a04399928625240118c9312ae1edc3cf894f12be030404dc09b06f50e46382843308561014399883b0ee50a664dd8d8d137e0a644dc430f8f561e7c504864114050a0609582a101960c3c1c8897b05020eb46af428181960e644c587070eae0bec14043998f461e7c4c28603130d0e46187812b053a032c2e1839112ce1c143ab839919f50e4614e80230e0e1bf43ab809b0721259e20284011b1a25444dc89bf052642e43ab89b70cbe352a4a8cd8d12a21e7c4ff864112e92546501864112f11bf61da82808b8704ac150829d0196008c1d6837b0136170c37e8a050f6e1e7c4f58bb314111bf6065893b0f561e645d98a068b87032c4de89bb0f261ea44df8bb313650c3e09582a1053a032c18783ad1abe0d041bd43ad886610ac30186010c8d0dee64f837b174a09d478b437b9c2e09b4711430f81960a74150812b06f6170c21584050046100418782c3209221bc3998305075a453c04d93a52ce21ba46c686fd12ca26e44bd89bf2172327c32f89b68dfb10047a48f6b1e363af47b68e2b07922f7a187c37b01960a74150812b0b8610ac00e8d7b00fe570414e80cb0c821bf4487896507863be418787b919510c3e215801d00fa417c0d0830f1ced1bf67a4890f1242032c3da828d130e1b7e19890208b8710c4013825b0baa081c4b389750f6e) (q (ReplayFast.packedGroup 6 0x17343578f530aea0f2476642ab8f6a1edc2028401216e14141c182ab13ce278c15485cd08d23dca103c0d9019e00a400e81f703ea052419882ad1202026c0658431040e1414283838313d2164c15482cd92da4c8c1304207880a1004067801d01b200a40fa90b7029227ec4f98587133e1b9c0e58331140a239442b88ad0b9e166a06cc33101b20526067809b0052007410381492c4e0a8620286eb0bfa169a0a4c14906620ab4480809b01960a842828c83061e1ee43d189ec8543081c06781cb0662240404d80cb080a00a400e8401245207d417d86eb11a61ebc2d389f9133a25542e481ff06220d5c3728d7e840f032ca3b8331042a0b346c780cf055a240417d87af0f62123a0a4c3310196081c150814928ee363a150c3310196240410380cf24520bec3d783470396026c2028029003a10045c886eb11a6169ca5c85c9065e24cc4ce895513f20c6437287288293033c48083790662032c4808207019e0bec3d887af091e0ab2067c2ad1202033c0a493b702a222ca0a4c0cf0662036615689010136032c49187ab124a032c28283810dea425c1fe40cf86620ab448081710136032c15080cf01b2373c0438599140a267c3a28975027e3bec0e681491925166606c80cb0b2f0cc43d5892481b3033c19882ad1202032c28280d90b2635e44f345938f721edc4ff40d981960cc40678901055a14141fe87070a0e0a8404d840508060a4c3ac85930f6e267c2cb81cd01b225d40a4c2a904ca05244b6459788563bec1e292ff1d51164e4e289e9097a128c49890d313a911a61e18f5287fb0ff44f6879f13d10ff63db87a5140d03664a787b712ad033e19882ad1202026c06580cf0a0a1ba406c820719060b34865894f0f4a257a166c901055a141419880cb0dbe0b32187ca030f4a279a166c9550f72253a103c705055a1014201875905e2408206cc0cf0dd22404156850505421644198809b019603643668cd30ee20e0c4b140d98dd21c1420284030eb2453c64187331b36073477d8349134e1e944d640cf8542164419882ad1202026c065820713420c44373830f12ba03640e685e71e0e033c2fb89fd03fe161c2cd88af0fea20e416683c30435033e200895d039a3bf42c884050046363c50086090f721a147fd89eb12ee3bfc04b8501019e15d42b38e0b01de3aa4781804724b10c3e19882ad1202032c1fe850113a251dc6c78399061d0ff60658431085627ac28487b90dda432c500420785420cc415689010136032c1fe82070196026c043874505420ab4480890b039a04fc77d42078dc21ec43d78d8f133a279c1cc82bb06ae073428089db1e0e335477d88e5139a11a43a0814b10a2215c35a8ea9106e164c1e4820687fb0cc406587b10f5e0ab448083fd1b1e123e4f383990a02276c25089cc87fb0cc406587b1055a2404a3b894f1bd614041cc894b09422532150c331055a240404d80cb07fa101428282a12bda0aae4f087b713e50a8620284030e0a0aac4f087b90f4a27c415089f687fb0cc4156890101960ff44fa87b10f3227844fb85010732271c25089d687fb026c15589230196026c19884050b5e1bdc1dec7ab097227421bcc32f20a50dd625c89ae855b0ab4198c171121d0cbe014801d0bfa180c5c842ad81960dd43d789211202032c04d83752de60ab41be832f06f2091c83983c92632050c12983bd0f5e00a400e8023010e1d0c7928dd71d0e2da48c980970b2207d419890cb040a2eda197c32f01950de6065809b0b2e0ef43d887af0e7e101420082ab06f2363c4f389f1133a0e644ed81cd12aa123c85b83fc8b2f3c1c3a18f00891f17ec1fec40b13f10ef62008f8d0e863e1a1ccc4030802359a1bcc09b0556032c3cc87b10e7e100c20080870e863e1c780947706f22ef42fb8399039a37ac4a789530816359c4a64399880610044cb89a31336102c6b3899486f310047c3840313c227dc1bc85f713de102c6b389d686f30074011904700bd0ab606587af01360ab41bc82ab073225cc04386030e863c04b65896a873325cc04d80cb010e1d0c780809b055625049148962855b032c3d5839912ea00a400e82ac8733032c3d78029003a0de485781f7214e25ca1bcc0cb0f5625d21bac901124a026c3ba83718706241a1a0c6ed13a2100c200937f061f12844ef40cf926e007401389d1019e3a7a155c40505550bee00e802305f642bc37594b900c90bee014801d13ea48a44d081f506620bec4f58ce113a20c3c25d8936861f1b9c18881cb0196100c20081ab208e180c11885fb26fe28044b289fd13be220c20586871e950bee06587b928ee2802156d22903dd0aae37585ae854b1ba4396876e85430a4c3ac8c82853f1bcc2424299996e1d620b8c29902e2248214ec029003a1bc46a142998136032c111817119fd088e11186850cda3e6a111cf990cf23eda10ec62512d505c610e817107ee10c4013890728820ab210ec90705560dd404d842b003a087467681ad00fa098210ec2ab01361aaa0d1c52f0f1505c6155890681b325744fa94851341026e10e809b02e20a7c7d980d91c7609bc48440d98046025c04dc29f043a34f46a080d90136085414e83a5044609f417a83f9003a44bc0d191d084470a7413f421d843a0a7414c421d843a0a8411180d9053a0a941a083a511761b12152c0cb05f60a94187837113da) (ReplayFast.packedGroup 6 0xf2c24a87f1157604a448d92070cb224347af8f67069a15047a483611ec91256041840308021f2424a8923095a244a1ccc09b0536100475a8eb9095658241cc8c7e89570a6c75b8401082e3ad2189c2751e31026e4928405080242e42018083062612ac2b9856d092a020c3ef8cf31246020c3f280830f2212b425c89b113b227042eb809b09022654054835716c112ae6768312893b340c24e84bd096e27a224ec93106f224d2205c49d0816275426189dc893b24c449a84a9125d1066201840101d21272205c4b1095627a2189c4ed0626101420090b9052600740118401123601842c3840b172a242432f8fb31f1e10647cd440b92361dec2018401120614ec7fa8913081614847c4458788021c2c38289131246102c2eb8d568a0310ac00e807d1a362faa247c029003a008c013848e89db249c04187cd0f8e1032247c90f1576064447f43138c060c4c04187e5081b00a400e8023004e11a2189c29b00460c4c04b8cef22810c4e487840d01061a4c3c885ff0c061724202840121720a6c014801d0046009c492891b12462464189831b0dfe235c458827f1212232c49387cd08d3266455d440d8c06172448381e1121e249448581cb227a248a1fec41b1f090a9e219842b080a0a9c37581e50c9a169a10ec977043a25ca1e5c5792c110a6e5ab8239080210145ab90b712360f2c490822f0536174c2e58923054e246214dcb570802101485b83cb07fa0a6c48343fd92362484a51890887970aa44834313880a1b5c37086d90b5e27ca168c31305a10a9e20282a6877b10d486f433986724cd20dcc1b92abd0e061d9827c81570ea40554379896a24b21bac093174d0d860a58b84863b17ac18e41b9956206e21a5c02f2c490d0619588f2866310e4779432fa3365802187c3a90f890beeb0e94cc85e31514a5442cd89aa5472156c67b2b510aae03795da854300bcafa429d8c1a3f2a14cc11922a50a062249194840310fcb4041f7a382580a0d1c11f2aad04a620284010819043e1f1904881b3080448440cf87460c841b083f2815710cc2188305074628a204dc40311b9020e065809b019e044c04180d90346043c0fb829d0662363c04380ab14121d0c7438481050102ae04d8083019603640fb83311b1e0a8404380cf0226043c0d18431004e10043cc8397134227d41888355053224dc0c580ab1cc63a0ca41885910a6206443983cb021605940948dfb19ce39c214cc08303ee0d04a5c41f783ee020c3748705019e044c218842b004e59641789175229d07de04186e9019e044c04d843308561dd48ac876e82e33a347388e771d0a52c46fd410f8346020c0678113003a009c08740d98346020c0678113003a009c06c810f81aa236406640d982e207dc087898f137a020c06781130136032c2028403053a5bcc1c490770dda26bc27880d883ef020c0678113013610c421586e90e5a364c3b782f12cb1043e04180cf0226026c06584310856007401381a303ee236428880d5021e1ebc14c80871f4613c44e6410f819e044c00e81a3004e020c0fb88d901aa10ac2188511134227440578e8709da043c4f541f783ee033c08980830346007401380cd053a026c06587af0532021c746899d015624ca14ec4310856100c28886ed09090a660658743019e0d640d1811302e2026c89382ad071e0b74764824d079241ca0fbc0cf0226068c00e8027019a05c449b89a1031602ac1aa8e7b1cc60aac1c441a3a452020a0a4c3fd1fd1020e065808302e2365a087c431004e043c0d1810a8107033c089809b0862009c0a4829d019e044c0b880cb003a009c200808301aa0334379950303ee13fc14c87b70f6a0ff44f3829f8e0e1cb4149914e853326c425489b283ef033c089801d004e0354060c6f3080611fa041c1710106263c060848106e903060658171019e0a6408980c1137e1e744d984ff135e02bc0fb8d0b1cf50a6608984312a5903063968707022610c42158027229e1bcc060850a8107032c201879f053e0a6404142ad819e044c2188027021e0aaea69878a8107026c3ba80cf022610c4215801d004e043c19f836f01060b74a6982e312f10a660678113019610c4215850b05560a6473d83c506aa0d2c73189a3131a15ac3c54299822610c40138298855710c421581130a16009c0fb829985020306060810a8503274c05789a283ef10142018cb905310526067811302e2032c202801d0806009c4dd814903ee13fc4e782ab133e03541aa80af197232dc14042ab819e044c04d8431004e0a76103810e85031d6473d42078dea1ccc1b5877083ef026c3ba80cf1a0e0dbc4ba4149822610c4215801d004e0ff44f487070e5a164c149914f0de61bd428580d5139e267c27680d9815e3a1a067c09b019610c42028029003a100c48082ad0662033c0a480d9040e0a04282850707fa1c1c39682ab13d2164c1498759229e424c14e81f704620b32155c0cb12020ab419881490502141428387b709722712140c2810a020ef4491420781b2052406781cb066205c404d80cb080a081c2d386b90de20aac4cf8a050b860c4447285bf18f2215c73f8c3d106e0bec64981e512e90bee2ed8b508557026c0658207080a169c3788596840f03640a480cf06620ab448081710136032c2028029003a10040fa81f7216e081c3d582ab1b9e0a0473f89f50552))) (q (ReplayFast.packedGroup 6 0xe4a060c09b00fe1d443ae8765080a100c16086d50e160be43828b59081610c4215931110b501fe04d801d0856030403f807d070600a401180271576031407d8c85133103ee0148027003a008c55d82a7121e10ac03f807d0136582449087b90196587407d890b2622301402f40fb854e243c49087b90196026c00e842b00fe01f41c1810513321ba407d410581360074215807f00fa0e0c1c38349020a3db207dc2a7121e026c202840319f63d2436a83490e662432062c2a7121e026c00e842b018201fc03e8383050e413c948840d276e1dd464186e9190a242c3c8892718f61ddcb048921072e243439180c481830a9c04d840508060304143890f081a1c14374814901961f4c3df96091242249c15c83970daa2d6c3a987230e662434062890b064e41d411782b701f607ee10e891881f7100c04d840d0dd205240658705080a0a1c3e9960905721d4c5ad87bf124e0a9c48789210daa1c8c1cb8733121a0314485832720ea072c0148027003a008c55d80fb0f0223dc84288f5106a241415a83170bc23ff41e8821b1206123c0fd83b0818b0d244538f6d1eea21c4337945e81830a9c48782a706e2032c1bc961d2c12030404d8907070603147a48f6d124204163448f7514d22d6a062c09b0182241c153837101960de4b0e80c5030a0bb418c8b5b070e026c1c1890d12421ccc0828c7b180e240c3748919072a23844914387813624344909221051a242218cc2c312190bb6153837101960de4b0e809b06920e1c1768b5b0582242a176c3790136030448383830eee1cb4490837101360304483838304ca072c1a480c5030a00a400e8023004e2aec49380fb121651349888c05043a23d447b88ff120a246441a908506321784176437986e2032c04d87d308190dc61538371121e0e6448b437181361ba40a440d387064272062c0d3018a052614f8916818b030404d83710196031404d81490fa6248a0a4d60906f205244834379854e33ec53a8cc92d523db20a4c2a70196587404d8b5b04c10316069809b0292032c062848306f210142018cc70ea50de648380d30292032c0628483054e1c3404d8d93212a1fba0a4c70d054e026c0a484331b261ecc3db83ac818b026c06082a7091e03141bc891681a7026c37480d31246245c06582a70f6e243a069c09b0dea1ba437980c1003a009c3af815501a6340c869839113d2127c4ee4391896a0e421c3c09b0dea242a060c09b01820e1c37986e909390e1e15380c1091e06ec241809b0862364c48b8927070e03ec8918cca870f101420183870da9120e1499609199111a6153890e88670a9c4d9809b029227a46c987b50526279a20cc6db0b9a1bfa1d6c29313710a7e153890f01361ee43d28921053e249a1ccc7b712450e4e0148027003a008c55d809b086210142018d930daa249c89180fb1ee1030604d8029003a008c0138abb21a60304489849f12210e1e218802722e909ee201827a818b031437984030a0e121a1bec6e912450a6e251892281f70a6c07d42a7813600a400e8023004e020c3ee87d708d1026e04d8b568537145428c8419122508760f582a6840b19bc6e4414d920a242c0e6891881f7147448140ab920a2484147890e8137026c49280fb0156241c0f28398815702ac07d8623053605341328906829b02ac07d8623053610ac00e825d00fd02ae0a680ab05360e948a0414d843a05341c380fb0c46081210ec0fb0c460a6c24a8906829b026c07d821d029a0df431181e1053610ac00e83ac854f1014241421d8866101410e81e70df223120a6c0fb0c460a6c21581e117da4acc13240fb8156026c04180fb086610ac0a68647054e1fa41d9829b2281081614d849504be04ec1c4414d920e02ac14d8393040a10ac00e802304be01f40a6814721d20c0c8a04495885600741b683ad80fa097a102c3930536097448340fb8156081414d8393065208f42e483a5124a020c3c8809b086610ac00e8023092a19341d6892300c203ec48584ab068e0d8cb398727121912ae1d2801d00460184280825a892b0e9400e8023092a1404030449584be241a1c9c39303ca241a1e5c7050e0e1fa21c9c433013610ac323839305363d547db959b1f310e4e04d8cfe86c30d841c989fe87332464312892087270d844fc85cd13e10d862ee85cb0ba627ca18fd6ef1ea904a647792988157026c09481870536249449389091242246c041879521ba23d445a88db2902246415387e90fce248c36c85d30dfe4a6418f890b11fe0b040f386f9035e28f40558be4854f18041534129810604a43e887cb08190c4e189826f04da386a189c3131c4d061e20284011ac504a6492808301360a6c014801d0046009c487890912420a341b08187072604a43e4891b2c122aec32c8f5f0a9e3d9a1c9c90912420a341c9892306361b640418791240e24341a68877079a246443a85f511b6246c2e986fe830f0a6c487809b12420a3467d80830e0e101400e840300461e0c36a83990f9214bc29589231206244c0c3806112023414251891086c30a6c484890f013624841468cfb124a020c383840508060d843c186d5073215c47594399921e026c490828d01060a6c218842b0052007401180270fe22aec09486ed12361424488865909d63d921b0c909121e026c490828d0106008c14d8431085600a400e80270732) (q (ReplayFast.packedGroup 6 0x454751472f822a3a02396c11d02363e0a395c8d5012d1ca66a280a3147d1c9e09381231ee24bac73d472381f255b2384c76d17251bfe21f94e888fb11f493c40a38146549ca8d958e857f1e442c142bd857e0af2276c06f09a213b237ac5412c61006600c937c8bbb187c2ee458f8c3a163a378c69b0ae22af2375c55f27c51b9ea178dbc8dcb2a546df46df87c6285236ece6b25d63c0a36bc57b15791b3616a918c8d8f051419c8cc08d8b0cdc92846b581c6060a359c24f2ca11ac62bb95ce8d5f4ab4a92440380d65244201465f9c7a3b5c7d546598e9e1fa232bc7fb107a256c77a44ab8956201a329d0cf228e1d246d281251aa50a3e10a828f281e0192327c69129b918f60938f808c7700c43488559164d189626c91e68c37202c13595a48c0b5a3494e4603825e47c2300c4cb0a82459c9da45ff88f228922fec1531db9179e2ad96d28bc303e4aee918a8bbb137420245db8cfa1a447dd45d984aa541a010c021009652340f745d78a2636e22eac25516d9174e93e8f2a816f001405b45cfaafe58420e2c1c52afd1736adc8db8848b06f412245cb8d2648a22e1c4431f4516fe7d2867d1e9d16e62d985b7952a36e22d7c3c12ae116a625b8f59078a3d222d3c0352556415c024914304fa450417a820b01b6017a2d0c2f5093d166e3cc8ad68b3318e45c643f18a360fc22cbc8452321081634482048b27027414c4587acda0a7229dc53b085a4aca29dc13501424a7451845399c16024c77c452f9e4e45dc70b4521910e222c8a38811105213ec001835703350936126813b0d81147671e80931ea9075600881d48a33132c960966e8a1721947a44507826a1066050929508310af615e82428a0340d4137932c89fb50bc7a044f784da4a82276c61b10f913ae00c918489c71334b3944b9859611e40788002896f0f0461f44ad88b6221c255c83d285e36e2175cefb07820baa00ec01d1841128e00e84fc81c70074071449f803a1cc224ec01d1155036e00e80da892b0074573448f803a14e2243c01d2d8103ae00e80ea8907007440e41df803a077a234c01d2aa510de00e922e886700748804431803a1cba215c01d2615106600e926e881b0074815440b803a4092203c01d2485076e00e81da880b007421b40bd803a02f2015c01d0055100e44293b4880359048b28862860f0a1418380c727910ff626f969322550f4641e83cda3863aba1d6cef11dd90e6612a9394872f092c2d1852d01ae4c0494e4395863247421c9c22f0126092c34b85a325ce0acc35b901487234f4cb5f4387a3863dfcb0b437d84ea16a21bcd59123a10dc600a84251062074a1b0c887110a20f4402871106ab0034814434f8996150427b434991260c9e40980028647049c876431d84ea2bf48e1431b8e9e484a18cc0f5018d0c5e37d832305cd0c161bf947085f309d49b442ed9d1e39c48e18dfa85871bdc8c040bb829e4be426c80ba83bb0b2c60b40dda77a107c9a740bb803a028401d927102164a540c18b6b01ba039c92081dd019902d63cc879f15b1000e05d800301690b0696f96e6854f122c9a6429f887e49343b6957285374b5c140427ba37a472c27196fa843b2a44516834f150d086e19181e72a3d084e1308aee841b00741068213005507ee00e83b30e6101fe1ab807e83d70f9c3f8418781263d2a0a6d4b11e5905263098a8d0c5104a6a89921a820b0dec90d40fb842a323a06cc41d07f9031624680c48197057c32940c5808e4fd2060c783216902ae0558fe11ec619dc7f240ab81563d843358f64815719c43418fe281370bdc8b1408385f20c141f9407f8dca23949b2874a805352c478e40279c0a183a011c6d906364a4c37f401d81060074153809b080a100c3c887d90faa1f0c23480230b6600a418d807f05821bd401380c11242249c6ac839701560f341a380c516b61b54391877f11ea236c483841903f5031617c8d0d1aee51c4118964503d6181a060c5b3080a17242ec836103ce16b2055c87111e221d446d8469072e00a418d8023013600743ec87910dfe1ac436e877f0cae09ea013c07f013600743ec82a7004d01fe00e809b0f86249c01480230b6611a400e809b0f861f643c8839700fe241c1c3872b1242242c6ac85d3025101fe0148023013600743ec879100fe242c05588f511b6101c94c40ab88d20e5c01480230b66007404d87c30fb21e444908d59121a174c3bf92990d66235c45889070b6e488406c407f88d20e5c01480230b66007404d87d50fb21e44485831b080a0d24453958110ea17241b088550de216b40e594748053007404d87d51245008e00e809b0faa248c011809b003a1f6449040239f7a246c3848023030e11a400e809b0f861e442028403124e242c482839725324bec46f8d17106e241c161873324421b5448486f1029a0c72013c0ab180a241a011c01d01361f0c38486f5080a100c16086d50e461e44200802311ae23c44938b9d1ff22422011c09b0e121bd4202840305821b543a8846906361e4437f86dd20a2244200ec2a7121e00a400e8023004e2aec03f809b053e1edc1be407f80fe026c07d85071222101420180cb0eba1d44060890b018a0d2448682c30daa1c2c382829b1225031604d807f0ea21d743b280c481f701fc04d84310856240428586f30292032c3b287510182242c1aa80c59a22) (ReplayFast.packedGroup 6 0x40fc49041ed84964f0202cd05b00ae12f402c85a5065a07b213dd179223d07b648d95bd082e06947b687a103da2adc0d3827b11b50cb619687f707e60e8c48d96e5082e3d347cb83510cee1a347ed435195222b541a88a868b4b0164ade824b0c92169447685ea83b708bc0ed45eb91ea079e2bd87a080b312f402b805903ce17ac49046458d22215c33c8f688bd71fdc32286370b4a1c6c179834506e65b9225ec057097a56f482a804f0bd6092c88f90f50af60fcc478830307461eac0f08baa8f5700e402f80c7175517ae01c95d10c9112f602c84bd03ae00e4027911701d6104225ec4bd049609fc0c290f50af61eb45398a99149217ac5834345868a101225ed03f20a61fdc01c804f03ea16ac38c8721082a1af43fa421b84362b521abc78d0f0e0bcc35c871a84372a6c1ab8a8680b34f04324805711fe016410d88f680b319242d280590e321e9a02cd3c11eb209fc64d405780ae069402c82550c92169447683f5ab7a24620f6c1ad0f65016612a80570c92169402c82f30e36079e3d381a59aea3e42012c14301f2009202cc78d0349015e5b982550c921694aa68057087e45cc0a583f510ce48ec30f850f08de528402c827f03ce0f540d3966083cf0e3c0f181e719363d6202cc255029645cc1fa86492a9e07b402c8b0483b712f48e841a584aa19242d2871903c623d202bc2550c9216942cf87ab122223b41f083d500ae43d42bd84bd034a3fdc0ed94ab2b21244612a86490b4a1c6487a857b12251eae12a83e327811e863d587a115a61e7456b47ab95862afc3cd8abc82f33b040bc40a3aa8e028a13dc12d04f5008e3d580228a0754bc281472d8e5a3b0a385d03f12210b0e38582c28fbf01248f74445888a1f7a2e1c4410b85163e2cf858e879f19c41e7493788a62d3249ad69b1c0524ce0368b7689b70a4c26d481b85122f0a281c15110350e6e01c839a86230c4428149318cee2a8a497c7912de524b630b8c0a92570fbc5c349298cf62aca35fc06d0d7d249e22b928e924b06ac03349078af6241a145c28b14d9248e01c87f7215a4984199805e85ef498488f40e3ada63b5206fc049012a33bc01c82f70616037c07181d723a124863fb9053208e339248dcf9112363dac7a583c31f0e1d1c54f8ac107ee06b40d38a3104f6248200cc01926bd24867c38e83024a3daa48dc8f31f0924665318a650f26299a48bc5471ea1243e2848cb5289524365f8879717e50eb61d6890d121e3f3477041a5995a069225ec0f7018e4f2480441a587ce23d42408917177e069425e8c5e834b1a340d244bd897a2c2248bd68f188d244e3d688f599ee3e723d3c8f50f4e1ebc3da8ad88f4f2a743d38a9e92231fdc82981f0875b0eb47e98ee4912b2254b268cf90f6e2b6a487c5510a863b7a486c5651de2153477348c58e3e1fa23d9c7b31189242e5698ad70f262b52484cc6318c21e64614490795322af43d18ac28f671e8456b879715a91e863d987a115b517ae55e8abf0bd62922462c8c51581241620e8f288b372a6c2cd8ad491ff3db47a48f790d222982478cf6d1e923de4b09869111e2317c3c98c6291bb237447f87b50f462b6a481ca0d14c612f452b490191b63db247fcad30f3e2b5a47bca552c32299247acad515a61eac54d41a58d223e5a04dc09b2d3d042e0d2810a91e715642a68f9e8f5b2e243d68c650f6a30b23d6c7af0f5a1e9c61548f19eda3d24b09869118c102d6a7e80b51a6e2a72477c1b32c5206ea1ebcc0107ae300a432c8651ed92396385953c8cb3196490987e891c33ea42a68fb491bf03e4b19434d869a3064611434d869a0d5c1a88c1e869b304c1a68c1491bb2a6c54e879b15410dce5418373069a0d5c54048db91b637a40928d9491b7049c0908e9691b330bc8318c5f0f3e30a246bc0a1007e4d4c06a41df83be2d6432443adaa560eb246ac03b026a43ca469c1212431068e3a381a3078a055c8d8835c9197057c08d87d08bbf00c42ef48c5957a1e9c55f48bb8916148a45ac093116310747a948af859611e4078820286a71ffc42188250ff221fc08e815f08aa0d4c8fb48ad806e1d5a455d2f325521fe22f6c0370bd922a620e8fa8914f591c82287e88bdb16343ab45df837e2c9c2ef85ec910710747664877822e502a147c28f052121d60af8e4690e70f04aac487184d6057ca1e4353a4ee0d4a432c41d1ee5216e10c8b751e4521667818b1b1cd5215e3478c7c90ab107471d4853883a3e82428c68b164d20ee2388e6a907310746ed483782662dea41ac25b0c9120c6a718e82903b3e1420e8f8a9033151c59347f585ee125a3f2c41d1e091f7e223844b1c8903ce01f82d9028603cc5cf4379828a03e401c84d901424f5c94a80fd06f11f7621f862582661892169c25505a51f5e01c80f922a204b49fd816718cd1f4e9148b9a8fa31544aaa47cda6123bfa3e5d00900d11f26018802f1cd91f1e20b8ec68f8b2094a0547c387ee28d23dcc02f2c411ea620b8f4c8f03487c03a477fa80a3b1a3bbc0a1025a48da3b9c4171d091dc6226848d0a7e149230dc61b27851d7e20b90fe8eb30f2414b926b032d13d608e84f48eaf02840154109803e04223a8c22f22211d2e16c814326bd1d063fd883d12b51ce634983988e53061408d8f75048e1ca40e393cc8e67047408a8ea08e5f046c3974731823a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162063c21d018e128c791867b07e912b63a088c68947087402c80931e9910d64748dd4881f015433c854d08a61df444488852776233443f85b32322105421388ba87eb1864136874116f10e9e3a08f20843b031c02c8791043a05be3c6907b02de442a1a8c24b10ce2f7213cc7910dad031e7cd8059082e09e202cc0c700b23e52167d309206e2d3a0f3c61903ce50ba02cc35100b219ec229877d018e1e443118a931c6a015c1678efe80b301640638f4c86a3031c7cd432184fe29e20f0c61904ea165c8e140c7ad8a07846ec80590f22188c5348057018e07841908f5106a2384498488010fe650bc70f4351889219e43c8826f1e064c245c0880121ee2d3c14b96130f621db413f8c1086433d9c78a8df11cb61a4417bc55f04f507863c8862314d2015c02c81e105ee0d44190435798c656f461443518a9a111c33c8b8109590c8617b80590f22188c534805703c21df42238e230cf20a2c78b42f780b21e443118a6900ae078433c84470a9a3be417b8d8104de116c20b8889110a36ac18ac8cd10fe24da17bc679088e153422d88870e82381c22386790a9a0b9622d8885100a221c3fd826f21dd0786223854d1e1207842a68f570d22377c13dc031164d083e2ac8b8083c338a46c586911701031e3c8862314d2015c02c88f32762020c33c845b110e1fec0638dd926123c0a063c8f300b21e443118a6900ae020c33c93b108b6221c3fd8889119a031c02c837b232218649848db8818f3be432b8da881073d5c6ef8e3f1f4a18ec784405999b2031c6ea80c700b21e4414382b900ae078404187911bb2377c64686790efa0b9411c827b05ee03e40a283391bfa47140d8820f28f50bde6e58d910596307417482e1276e1d9c19081e285cb37646ef877d087e1e446ed82f70e1e31dc9db9053207e30745d081cd18e107860638791050e0ae402b8da8818f016404181e10f220a1c15c80571f2a38d47cd877d018e152413d82391dfe3db403491c928223a1416581211836249459c40c79f2a3e6c3be84571dfe031c167c28b1e4507863c882870572015c18a82e500b2020c3c882870572015c2a682cf03c208e47bb80692392504474782cb02422a144928a2085cb1e4414382b900ae0b9418ace391f5a3c0c98488010fe6470c79342e58a9a0b3c0f082e485ef5b743c390a32c590b960188e3f10a23eca167cf0903c319e43be81e081071e443b695390296093c1f1954f2dba48a40f140598106375404180591f290a2e30c82752386079e422866483c3079c56b405981061e4414382b900ae3e4c77f805903b63db2041c08303c109eeade907b238907860f38dd9043a377a041c791050e0ae402b805903ce07847d68679089223cc7cf8f030e4e020a0f0c1e1043b19e4a8541e78f2256f43c390a320f6471435c87a7218a0ad20f0cfa51e123ddc0edd309206218f202cc28705721e44b418058834b115c0df861904ea473a057c2751b71020e018952280b3020c05783e321460162057c3e3049e0784041c057010602bc3d395bd06a2242a057d05500ae020c1a88357015e15ec48440af86a209fc47981a5062630443d8890c8107093c1f186492a321e1c81f81e280af015c01c8f9d11ea105c11a91ad1f21015e01c81db00ae428c13d80af01f2079c3aa876d0ece0514b4e80830daa4efc0e392390bc213fc8378b6511dd020e04188dc815f015c13d80392146079c21f876d0ece0e9c05782350c0e4ba48d682e50c72128c91283a3038e575a057c3a700ae079c13d81db21460bdc85095f709ca06143d084ff0a0a0a2c1a88ad3150e2b1c554821d0db60c5405782ce874f015c0ed85a30c860d4453041e780ae09ec0f342f780ae428c46e827b84f60e9c11a902124520bda1d3d07d124509ee01c85a30c8642bc85687f704f50b96172864b0c3a171a1d1cc2f11b20e8c3db87a518ed0e8e46c8c2f186a1e7461843518c8a031a161c26b1e8d07b6098810c83b700e412581ed07b208bc0ed96850565076e1ec83e903b50a2e5178a2d0f3628ca0f3d0a303cd078683e968b215906967e885431fad031e7cb86731f35016687a857b11b1015e06381a500b2015a063c0570b46031c21f86472dba187c21a852d0732078210dc7a91e9507860f096fb0a220a2c10d8ad515ae1e4c3cb8ad30fc62af2145cf491eae0a2c33c8f4c85172b5456b83510f2648a456941e18b36086c2cd8f4d03af19e47ab40c780ae031c296827f0732075c7ac8f9d1f76079453c826d04de38820ebc1d703c2086e348867b1f350786ade8ad515ae1e5c36b41d79e9209fc1bd8f4f0e8e29f2063c057272a14b413f839903ae3de47ac80c703c2086c7ce81e58cfa3eea063ca43018e320414541d78f4e194487a8906818f2a6c1448a7880b3013c9a68039046a01945cd80ff29d63fd202bc059087e015c1d184bd0106075c06381e50c8e187cb7d915707e60e9cafd41e58c6e1012063c3a300b210fc02b84bd0106075c2888bd7018e0fd40d241d7887e10d426b84d5277e191a063c057074612f402c82c31f8a10fc0278039223e0fcc18181d700be06a40d780c70a1a3254832841483af07940eb86472806162cae542c39f8a10fc324954d0c9a167c902861f0a220b0c20745118a1206b428844bd8746015c1f4824b007208bc00d91c724610e8e47a87a7065b) (ReplayFast.packedGroup 6 0x12569a691170b1a12523d5c7f107521f9a324c7ab0c920ebcb1787b38d12111c20b8f870a82132ca5b93bd17022df434696d31d063bf40168f6b01f20b64b3c435786ae40d23d5c649075e3e4c6ea8f85089a132c1ff806b1f36184c878887b0ff21fcc4ad8f228f3b185c791477fad7223f2324c77f075e1e7432447a98d120eb2324c6891bae4ed432488848f4325c44b7935a8c93377c48e86488f3b1dfc34483af088e1e743d08f011702289c75f87a88f4301ac34484470a82132c5c08b7d000e4d6c784479d8d12111c3ce8d2f0f42037c3d4ce37175a3c923d0c689088e3b2451393b316fa221c003802f0ff63a1c03b811301424a7c792479d8d12111c2a084cb276a4ef45be8887000e144c27c87d71ce11dfe1d7877f1f26375477f93090ff201ac3248f9a8eff013c806877e8eab1d54499477f875e37547c98f970d061e74763877f09ea1ffc23b884327363db4a938e8508e237523cecdd51a4e037c3ce47938f2637523cece350f2711543c6cbad1e451e1e2bb8abc83330f040cc47559fe6147c58741d3843216540e9471b81e2286236dcc3b0e7e24d236bd27f2db116c62bb814b07ce07ac2d893748da716bc01796548d7f048c8ec46b98c2e4ae4544468d824e4f1419141eb8aee1d940f541ed82ce0cfc0f646658a362faa32bc15f2ab913ce265853f0e9213ca325c6172ced13d626584f48c9319c4309891f292119165b595088c87185c0df826b239d18f6026804b22090c5e9b6831700c9186e7d485951e05037eae680df14c10ebe7ca83af1151167e5d68f26886b0f0430b826b0c36462400683cfac4621221d7cf511f560ebc21a91831f2a0f3c6ec8e390c723eb21e7cf95082e39947c443af9f560ebc21a8f950d122f4402791991f5a12041e7855189662aa21d7cf950b3e3eac7ca83af1cca154471c4639991e085431c45518aa208d47d68dd90c7309bc40185910c1216cc90d88c7119e1fec40690ee8aa3112c34485511b623c3c78a82e58aa60b922a8c6890aa209bc31c90fb2612200c64788010b22085446686d30c1118e6225868904f6116c64880099112002444245519be23f74222c55304f50ebe7ca8689082e378c1d784450aa2391221acf51086a3eaa303d189109616ba21acecb1f2a10d430341d583aa4cca303cfad0ac20f3a2f5c26f243517867ee855b0bc10f3e9d388871112221486790f7119a38e469a83cf2c2d1786a588f448b4b52c479a4435886a3e542cfc4170b033e242a1c03511cd10d67a88faf1f563e542a184350b3e1602004c00921ee23341e7459fa0721a247818a6104ca1d9456a8dd92612165e40088cd21ee1fe469a8e39079e3eb22c0c435082e39142228de30aa32eb479a44359bb21a2421a45439f2a1a2427c4511806214362b08b2689ff15845c044f98afa0b7c55e42ef8ce2184c13784571006323c8148ff3206a2c3ca0c866303fe4eb402183a105dd0fd605c881709f10ebeaff83ad84be29821abc80d0d7d087630b907104d656b488940a7814e08747ca425184da1d048a5421d84a201643c883570aca0eb433c821d057f160c1d7421d857e08721d6c0a704a20d5c10e80590f223d9c34883c909fe0afe02c82be84a30eb421f8251014e3e540538357075a1e4402c83f51ee20f142b28dd91f5a046c140829b111600bc4148e892b8655621d6c0a71f2a087605380590f220eb42c0821d1f590d5e02c80a71d950afe15f9268814f1e4402c8583014e14343c8855106ae3e6c3be843f06a22b0a1abc0590f22160428680a70a2215443c88f4d1f3619ec1e4877d06ad144628680a71f263c8c2658f9b0efa154404984531c6a057c13a88a48a1b029c02c8ec68a0b3b046ae44ff87ee2a6a1a8d6dd0f0e1cdc202431591120c5444240a780b2029c348835089af2c04202440f95ae41ec53c40a780b2029c1a8c7910b060d42128c251260d0ebe1fb85a918510d462a68abc814f029c33c8ddf26863d5a166c0550efa111c2a683ae814f0b3405384470a9a024c7ab877d082e116c7a5888500aa0d421d7c88506a3103c9dd887f04ce16cc8d2935508290b3633c80c7014f016405382cd09ae1df42a6879106a2388c7598abd02be28ea1a8c77d087e111c2a680590f2213fc1a8845b110e222c3fd882900e60ebc7158dfb0236570c3e843af8efa1e444658e7b24e60ebcb504351888e116c44387fb26120d4475444ff8efa10fc2a680590f22093c43396a089af15347688e3f097b55040008b2687eb160c93442cd8cf21a2c053805914ea1e447688e3f1eae3ecc1668f771196046c41087fb161a53c478442cd9a9610fc3b695392a86187c85a813f0599029e02c87910b02029c2a6821d8cf22af2053c0a7018f024c7ab40a780b2029c2238ed11c7e3e949da815f023a35c2053c0590d163b4471f8f571f4a3ecc20b811d1f1e08e44558001005a4a34077963280b3031c7ca80c700b223a46ec805907ea21e43c88e69075e5754053821d09ae031c25e8f5089af10fc8f144bd8d2210d620b93b11f5a3c9c7c4874100aa231cadd43f5818e3e5402c80c711d237647cf83f51ee2024c7a8943521aa10d21facfad0cf223a46ec8f2707ea10d4251c741110d10d69d8864f1f3d0fd67a8824f14c1087609995330eda1bfc98984850dee1bb491c836303c5031e10e80c7086a)) (q (ReplayFast.packedGroup 6 0xed67ca80150a4e18147ce87610b623e5c20d8f85263a1dfc1da46058a4e3e6c7cb8f930cee470429f8e850902048c23c8b3f0836310c9dc8f848a4f3d34285cf9b1c6a13e6791842f84de115c30c874111f6201c2c6440988e23a121e5c3cb172e3dba1e5c127085d0ebe9d88fb31f5a3a3c1d78fa4876b50b48208834875f1a3c58d431f9e9a40d471a41eba58a01da037c1390305005603780151ea901be00a806f0436150c18f80151e9e0ebc03781eb1eb23d34759821b1c46057c45883b51eae3be41dfd25d1e2d0ed601a87e30d710c7e0f5801509ca3d3418f84f8808b11542a284cb273601144478613259101160af84cb2736047c4478899100a21fc964882924a6056404685270c2a065c0229325073e0efa0f5c3af002a01bc7a681eb27a2125409541eba306192c5df8f4f1e921d2437a889721c2142c7ab41b58626409a037c0151b8a0ebc00a84090c0a01bc2a38447082e07ac024878d1d660c7c22d81b5110e3d3c3fd8073261239dc77c8037014507ae2a3812b03d618f445890392d9e388cb778b2683d713e43378f56836b111ca5b406f875e181420480151eb2371415c806f0aee0f9c3b287ed079607ac9ba812b009e052c0da8869082106d601b80f9036a0ed438f913501d24d3238fc71f2cf101be0378f4f0e9b11c473b406f9e9e245c265814301f200dc8a8806f2cf211b47ab96ef06d21e8231ec13f09b218f2358c1430375181600a8f4c881300547ac83af1e9a10247a48dc51d664a043fd88872dde4eca204cf4d081215dc48b96ef157910266e286051e9210247a746059b8e3d247ad850f899614fc34644ed8cd64eba204c4cb0a821a32037c0a1006e33d200ac3af00de00547dc93dd1f3210242768ecf1bba0a342a784171f1a111c6a293b31702221c78387fb213e01d4746802d009e028a276c40926ea052c26c93d723f63e6420b945488133e646ee8f7508123b3c2a7811b00ee1fec44392491f6d10262bb8f9904c21f44146c67d1f6d09a65d68eae84cb3dac0908e82844f43dc466880505dd005603793dd0029070e09e84d908824bf4287875d0c0900561328227075e01bc14686b10a8e102420b878d0092111c2a39359110e20f4867834700721a2427280a304d2322c6438db9273241c43708ddf09ee00540e1844709da529c2894269888e4d64443883d219e1fec1a3868909ca2df484f8005000e39c49cc907109da24b499586e10e9a09a49b194648f1b3b0469144098a6210243214531827e136429846b1844e105c132868900de0ebc3c6877f0d623e423c6c28d04ca089c1d784470e46151c9ac88870ff605c484f86439b0652c46dc44359c662eb47904409888e4d644428805110e1fec5be909f0002398c9298dfa851b089c3448e7c84cb01bcacc87a9044f01bc9ee8265075e01bc7ce84351c6a089c14684088a2f070ca52428d9baa3b1c0248f230c2e145c01c80491a5604fc0518e85022a01cc2a580f110021ffc3f988252816066c0ab828d048255a228bcec7007234ac09f80a31d0a045451640a3814257c405144099baa3b1c7b6811b00ee1ffc4128261143a04e4742854b0b5d099603795991dfe37541d7806f1f3a10d471a822726121ffc41288010fe63b1c02484d904ca3a1408a940b02ae45f47914265a4e622b419b81bd26563c8a113c049230615dc6ea806b0c863db4132877f1f0a10247cd96e10c26089c11a91ef1b4e21b4742848d024204cc5a142278efe3e141ff8d2b1f36012488f80391a4e3e5c03185b5044e412c8738c5d22162d541338517235d0996321857704c9190e2bb814b07ce05940db4265a3063754099887902ca0994aea443580de0ebc3c686430f265bbca108f6d1d8e115421a8f228d6b1ad489846439d8e057c77f86431f351e361d7845500de460c3c68dd484cb099474242c18a9e0b023f1d421230604f405d906902020bcc5b58717065655ac903886f0fd11f462a38bce8f571f1440445318f5644c2132cf6d04ca048484185308f574a54a7b956c8d6b136401f8139252a1ad235cc2352c6518f601b9061252a2c520c1d061252a027c0c145d3961622e400695aa82d715dc837863d1bf901be1d7806f1f463e6422384171f1a174c71e816b1d9e150c6ee8fb70cfa52da0b5cf99082e3e346b085d31c7a013c6a28fa3225e33bc0b5841d1f62150c89a8ddd0c9311c474645d39f4615047db9249110a2014814800f0ba50b0616092488b1b000481440278f56009a037c3af0c9201bc34486b909f23c942c688e91c6d1e7671994b11e411ae61d7806f0d12192435c93b5110e105c2658541088e247c48e851326b63c84360c5431c7d1ae603783af0d124ed444284cb088e24cc2a0814c8b1b151ca5844258eea2b52037c649075e3e4c03784251d8e094c7b696ef0b19094e01a8253027601ea2c6c79d2211109621288e91c69109626584552dde01b49e88f6d0b1a00542128da511723c8c81992a28b1b4f447b686b91e4501be77f858d1d8e01bc7c285431f3638d40af8643a4ba3c8a037cf931d8e0ffc22686431c6a1234791806f0c2e4874915464381923c8a2c6cf930b1a013c2a191991f365b8471a8e85090209bc23c827f17f1163677f8f9309963e141ff844d0b1a38d43218f228c9703e40a08aed0d81163622683ff0996450c79182670c95) (q (ReplayFast.packedGroup 6 0x3fc6ee86911e0e00c42af8b81164e111c32f40df80f603fc06f8c890abe20e4b1783b50c8506ce137831481bf01ec07f8691082e06cc10e803903c6082406f86b90abe38fc07c84491bf600bc5be41e3843a00e40f186b90c7203e4747802f17050876115821d04ba3b5cb0283b484bb1a447058e3f0abe11245c0422b8d2218e417b8f08836701ec20b80ff0d2208ac12e81b30411037e23480de84bb1a441d6422b80f6112c5d68904843b105c7198efd1dae00c45bf8f8884131e447198ed71f1205bca858f8e82e300bc0b8420797023bd20f1c44b010a105c21a41bb862a116a0d9c41d1c7634f406f407b80f63d32067c1230e8646ec15087ff084e58ea03dcf990366460c07f87910d0e3e4c3a1855500f612043d081e318a2310c9f6836f197e15ea03dc1b323063e4c07f85550e861a1c01a879120be03e40a0842d019e01ec9e881bb1dfe3c8c63090710af622e476b90331c6a09acac241e38f223db43ba874518a106ee1bf80d10de632ca067c7911eda1dd41e18c332cf2033c93841b39f3206cc75f8e34836737540f180ff0d0e1e440dd873f0e8606cc7c98e850296427c40090f70fe63c8c1358bad21c60a5c22a833707721ec47ca83890ad648a43d641b381fe06ec3a1803701f206cc7c9401985b200620ddc1bb01fd07962aa82a1084e4d720f1cdd501fe3db43a281bb8d0e08720d9c79125d649ccb3c878b2452081c06781e282ff4adc45c907081ff03fc7ac81bb230606cc2fd84811f4e3a4423c81e5155103fe0dd817f045606cc3118a6904121ea407f423d84d609bc7a14209837605fc221905f045615c48c1831b036505fe1158571037600d40bf96ad009e239412e822b037605fc07fc04f11ca5ab42b88035222e4d4403180ff01ee082411e9591220a1e14821417f836606ec8c1822b02fe15c418dc4810256105c7c7867d0aa22af20ddc22b0376378476b8e411eb23eec2178f2e83770c6c0d981bb0c4629a4115812b0f5222c218dc22b037606cc3118a690f9a1ea441c87cd037606cc18d822a8f53013c47285710f510c6e02788e50ae2188c5348ed7222e10442498491063621543f1842f12091f8e20e8fb28f9b06cc20b8dd3036608ac76b8793882e3e3c71986db882e0bba1f6c26f0cfa4c2481e87f9042a2014032804120510bbe2178f2083770bbc7aa82ef037606cc1158dc51eb23b5c711812b009e23942b88cfb07da22c49a69117092616f488282fb0e7e427c400963f1ead0fb673c8b1d1cdd037623c855301b90bbe0d9822b0f260bbc6b084171f463e347dc804f09a6513c2b58d45083a10442098fb1092612443f142ef836608ac76b82ef1bc20fb472042ef845615c40d986890f263b5c20b82ef1bae374c6448c8d1b06134c027944f083a376c2098ddf28a216f41378bfd2012130457b42ef8366105c11585710f2606ec76b87e709a61f34027944f05de37ec651909f1002438420e8e3b269a104c24986db1c7d0bbe269944f009e23942b882ef269a18e420984930922351c3f1c5bd0b761f8a177c7e9213e20043fc841d21ee23344028fb31a7634fc17747e9883a3a2a3e6ced70f991f9e7438d311a5a38dc84f88010ff243dc466880505de3e9236dc5bd0db51f8e88289351f7e50723e6ce33089610d23c9c1bb036608ac3e68fb909ca50cc2408571051a1e4a3e6c1bb036608ac76b87e31bc21a2474887cd1c811f8e0dd822b0ae2139424081b30d123b5c2a98c4308f205c23e8d61d2a1d1f360178b8a8f27154c62143e187c20f5418645fb882e466c7c843ed99ee18e47dd41bba5d608aa0bfc57101f205040dd83e702fd06ce7ce822b0ae206cc1eec3e70de906ce11581b30f2509768d686d1222e1e141ee85fb0fdd06ce2b8812f2ce205a48409049146d05fe2b8803520be03e40a08c99085a44940dd81b300f6513c1f691d102fe09723c9c7931e991ea69a687a9222d1e4e3c98dd48a4f149c3e647a98926124418dc5bb0b7a441418d82fa8f4311e4742479384563b5c28544f989f23e6a3aed2eb12011c7e01b88de8deb05a409881b68d63134c0b4933b01ca14d2293c7f9100a3e6c18f8f84843b087479143af81f21ac21acc26f0ce2201c40590cf21ee30ec1ac829686af0ffc1ab422b802a5b141d78dc50dea0ebc00a86230a4e29a41158de1191a20da115c3af0a4e1bd46ef8dd90cfa08ac2408237139627246eb8a4f0d5d08ae07c8037191a105c1158dd28deb0ebc41c8527875e37521d3c3a7110d0ed60248ec12bb10ebe75f8015075e10fc1da86f51eb10ed61d780150eba0ed42938e38876b0ed400a83af0eba19f438f475d887e1bd47dd471fa762188c534854717021c7c02b8f0a8e3f10fc37ac5770d1f1d84721463d889658da1d7c3b5075e18f47a88f4f19fa105c2388f4b1cee00dc07c822a8c7b0ebc45883b4875f0ebc71c8fad0a4f10bc79343af876a0ebc29385470c2a1a3c92446159d1e11c47d24527888e105c01b80f90a8e149c33e92491702221c3a086150d723c82293c0f9006e105c6a58f8f045758cc1158526875f181431e83af17c21a3e44387411e4a11c4738463d8c0a111c2a38b810fae18567058f09085e3bd2302c67d0d1e3eca293d15d2cf2059c0b195ae876b3d3400a83b50a4e188c5498f9d1a5620da293cf950a4e3e4c204d1c10811) (ReplayFast.packedGroup 6 0x360c2258ddf02de2a52021cebf0086385c70583131c7d010e02c82e50106010c1bd8669089601ec07f869302c210bc5458f091f76116c167854d1eee54547d641619e5a3bd479781bb059e3c9ca8a8f1a81ff03fc2178f09259e3eca07fcf2d1dea2f34794407b80b20b94041918300861aa4043825f0d560cd40bf404380b219a40c28f231dfe3494694807b1c6a2dd41358f9b042e18648e1845701fe0a2c92e883d036a1a4c1d088c70086217c7ce919102c10cd62bb814b26ea0f9c3b2934d222e11ac9bd838f0bee16ec37d90770fd50c4ea1782ef8fe62e8a172c08323061dac75f879305c90ba67908e33085e3e3a172ce351f0a3c8c77f80310f0101ee71a807b1f2d05fe3c8804f23060a4c334817f2da201d459382e509a6513c472934d222e124c2fb85f90b7a0c348829009066a0ba437d8bc885cb1fe44028801119a438422582e51266585c7f98b0f0a3e165a172c5471f5903fe04382272611023e0338bd929e5020e04188e901065b14041808f006a016418f80fe83671654553408f81065b1402c808f010e105c7c385530f3904a620b8f868107023c02c8293010604a46eb84171f0e1dfc98e83b51e02099c9678fa08253020c76b808f00b20a4c33481b30efe4c741da8267276204a441c8409259e21620d9c0831dae023c02c8669238258bc20b8f891d06111c58d4129809233bc98e91411b4d020e0418dd71c6e3e942178f248107023c20b80590cd2020c6c18dd30896377c09481b30d2637843278889119a445c12dc5b3041f55946dc41b3811e020c41c41299bbe09bc22584171ba619a46ee91170aa616cc094845a8107023c02c8669010638fc0d9840d0892105c71980590cd200dc07c88550d261ae4720820f1c1506ce04780590cd21aa4206841702fe38ca041c08f00b2020c33481b3085e037473841b381ba3a3a041c2e5011e0164334803701f2096c34982ef0d72020c7dd83ed1e15020e22585590c9e020c0d9831284b7023c02c86690fae107412d42ef882e0bbc7c742e5811e112c02c8669010e1aa421a8b8b005e0b94747443582fe105c3d992eb1f11103606e8dfa88130374745425b888a3c120ddc54d03750906113807482ff1c7c2fc9116828f09ac1378dc0811f096c474825b2d8a096c02c86691f2638d47cc80ff08123a1424087a1011e4f440a38eff1e46185c0df826b23b640cc45c862b1f3609fc22b897d165a13a48e7408f9f263e643348f6d0e92194c403840d1dfe40e47c291711e460ffc0238617151209ac0bf808f1172132c0ab9033025e3e541209080881b04943a482cb081a52747cd440d917a22fc40988430006476427d80ef1f2a14f497744099f3234ac01a829301f20184020804f009a012c7c284510c964f441f08eff1e46285430b81bf04d6055c8ef43bd8fb2505218fc04f176a46b2113c801044e1fe212dcdd51f26075c76b84091f29075e2858dd481ff1aa402c407b90b63bfa02cc25b00f603fc02c8ed7077a15ac7a681d7063d0ef603d96c504b637141de80ff04b6075c12d80ff00f601641de8f4f01ba0f0e9758e76877b096c7a6431f84fe0dec2af8bfc86370f0c128425b81fe096c348807b00b23b5c104431388921a442ac863b277a1b7212dc31f009e01ec07f805911ca3b5c3c88f9b0cf60c6c8c1843f2a2a15ac269827f06261774202861d077a124412d803923ae04cc206425b84b62eba18dc07b2d8a01ec07f80591dae3e6c18d8dd51c6a01ec76b831301fe19ec3c8842f086a11a46a882350fa511a612a87910e1609fc79d870f181d10d67b6875d078610966cf8076863703fc7cd807b00b23b5c2128e0d0636361a212c31f01fe3e6c27c8dad0cf6445c2d98457152a36ea18fc31f02560c7c7a643a3805e0484801431f80f603fc02c831f07461a448c195151dae105c2128d851c9238b41e182511c31109620b9183075a1b6c6e943ad882e3e3a1d1c0ff00f6016418f95151eda0f0c8c18ed70746361c727867b04a2386a1d1c0ff00f6016418f95151eda0f0c7cd867b1f0a09bca1d9034863f01ec07f8059063e3b5c348841704fe29e4190913286ff09b470c432184de453218fc07b01fe016476b8e3500f60c8482d80ff00b20dfc6ea8ed71f3610bc79c8f85063e4f84742437f80f603fc9758058864301ec07f80591dae0c842938dd486435b1403d431ba61220043f9942f1c350bde823922920a640fc91f416f8b66445a06fc70f0b2a31b203dc16f1eaa05bc03d80df05c704ac115d0391161037e07f816f01be460c839807b0d0a3be478b86170c5622e4819958504ce450c1bd416f81fe01ec0b780df045623a471e416f80f603fc34880df23060b8c9e8816e85c701ec07f80df04560b8c2a1822b0d22460c7058e370e86385c83888b9206650bc36042e38d22460c3c8825d00923b5c87a857b05ee051c9f68cef225e49fc62982e318c21d0c7c3848d1f3d0b8e3c8968927520b8c1d142f78f2224bc3ba8c6084bb105c719422b8d220214104c37b064105be3c8892f0849037e06f8f5501be33ec03d80ff0f221a141048dc5116208ac7118ed70fbe0ed47a8886d1eae05bc7a5848d18b508ae7ab821d963a3c5a104c07b01fe037c67d8dc51df200c45c18e231162078e1da812a81bf01ec06f81e30072105c7c693eb046a46b20f1c0df00f6)))) (q (q (ReplayFast.packedGroup 6 0x47c29d82731d1505be01a93df10a60fec0b78f731df6154c2ca8ab90ae21dd47bc8743159505be049841d1c76112c2a9816f0cde3eca0b7d3e5006a4f7c86781cf25d605ba0e7d1470aa605ce23c8b9882df3a2c73d83a11cd502be20b80930012375c6c18dd30896154c6ef91170c2619bc9d385b3111223340578662829b0a1c15c80370d190526344826b029100260b986db001208120a4d18905ca211a004c0091da23d5c2d38e3f0ac20532004c009284219bc2d3816f0292380471585612492222487b818986f646220a4c1490b4e05bc05980090292013c2d3816f0882134c20294211d7a330c54696172b661cfc7698569259a1074284814f1d9a149488b85bb2d2905be7598e230ac24e9c442837b05ca3c5a0a4c417001250841ef4009888217f400440b382de02ca004c4410b6e150c88b85b30dce00240598e2b0782158492488871116433c41496172b6655c439f8e410c9637ea059c66f089209bc2f588cf119a213c4068889052e2c3c0c49358801319bc22484411d7a3aa46618e0104de052454685eb2b66585c46388cf1da6002439f8811109e20349669359052a40a4089814f096613040e7800b0166398a373cef91d66388c2b093a70c77221c41e91c31e2d16de20b83df9ed6105c68e8f4b2da6169c2b08e3324922a3431d4205840a58bc81c87e30db616da102c6db040a58bc1ef8dde8b6f05cc88d8dc51bb618bc6dc43df8892445c2d98da90b6e3712157c22f0072017c0808247045e024c17a82f307be0aba36dd3dd1bbe05cc049911b1b064e9c4428db904ea0b96402903305c91abe7c780471c7d05fe705936f1c5505ce22c80430d5e013c4728287057215ac8c1817f0472505c88b85bd0f960f640b981b72276052c1d98b128d9b0c0ca2b46afa30658ba355c56b22391a863508de08d2304741e0916128691a3e08992948d1b0f8c50a814301f205cc346921484e309c4045434f8ffe20943fc887f023a057c9449277069d1a3600f86cc84e711e416580f104e5159607c877686ff1d842bb8508857f116402182be864309fc53c832106fd0afe00a87910aca0afa333c0b301de4732332c04f08224fc49fe948a8cbf197c8e1465d8cba3c32317d2491112233433e844904da55949cc85d10c5d197ea5796b48cbb18ac79945998b3215ea290c119110a201407884790cbe1484000865c8cbf04644428805110e2044078847905321484005865da0523d22329d6672051193e33e8f4a805300a47a44401880200222f8d4050be223ea315c2190c5517d66aa85f5279917c600291fe8047131c0cd84fb099a008a1cfc6130aca1a240278077200a20043ff90e121ee2334412961721f2198433186e10be20e7c392946107824daa321c64317c1192e0a792cc8c87222444288cd0c7b20143aa45d384d6174c80c463bab66002213cc279002918e69758dfa867b46e408f8c268383406483886e109ee55940e0833d275517e631a8a50863b19f42258a950bf20c72315c1bf14fd12b6256862a8c5f19f489492488c57112433e8cde8c0315845be45fb8ab6153c72845f980823732155c26d0556079c28f925c8be346fc0c945a18e021c0c333446b8b3a11ac37f4483890654d22ccc24f07161d8c34d88a72715165e12782ae8833136409c84188b273fc495044d7887e136409c84d72ae515660a7859925f11546387877d0f7507ee38381fa8a9b052ca6f45278d0a5172292d06b0821142e099856b02d24204afc8f7c8a0f33c404545019da23abc18e8ea889f31c3c5ff44e9890612449c0434d8ec20d3224fd6ab1de90bee350856907d60bea234c1692bf5111633a8f04869b0fbc2bb87ed0fe2481c9db834c8717481ca448763071510d6974919d0c11109e1d5834480ab015447e931d269633bc0ba81030b410b3614086790599103622c86690d0a00521c6c11f071a011219ac805066910261f186f487e305ec2c9912a87431d24317433582be0e8419a43edad0e127a1f3c6190be10e3e12787630d3623141c743b58c2609d40df91cf001e477a1d0c65d26d10d1685f873b06890e363a186850c010d7e193883e869f111c2a08524869315044f286ae84e704641a48ad08443137c28341fd8e9206fc01982cb024a0d3c44b90e1105e1fcc4358a8903a256141af868503fa09cc110433589964b2218fcefd14b23e2a189c66f275d0b969659376859f0b6412a9527026e0b3c6339669244e0cfc3b4838c859f0b6446b429380920fc4332805e843b19c4a4e826f1186213c8c441c5809205ec80988ad038a442a10dd117009e17b20ebc11f0a8a075a10bc6710a01078e26f949a83af057c65d96e68033050c00c41bb9be21b9c6d84161a21e109c34640838e9220043ff90e11086354c6d24059844e427a021c0431e9a058402c829303c6020a0dac0392b22017a0b0c1612d8a010c02c808302c21a4c7ac8f4d1c46112c3348dc50abe116c44388850ff620141bd90ee82c3020c02c8161036a00d418f41b580863d547ab8f4d1c4608746e241618086086a07fc23501ad020e02188b11e99010e02180832bfe0582041c0430106460c0b080ff082e40e41748dd282ff460c41c41618106016435685770d5210fc34740ff8106460c0eb407b888e18f200cc0f90031010e041918300b20b940218da91d7e460c6ea8db90cd2) (q (ReplayFast.packedGroup 6 0x20043f98185047202142b093a71f5a057c929834f001a3e9426c80bb1eee04fc796932b066e55a4978901116d6542427540bb8ac2046c43b81951d1e03bc01b963281673c0c784854f0cde12f2057c0af26121fec443803108962e0c05993a701763b42059c54703aa08cc76540af84723c0c7548f090e3e19bcb67881880f7002402287e5006210747d48547015d011601482b9001201ec059804f082616ec2de934d0926124447285610292066403a8b83164e2004334866f0fe63c247968fbb008a06fc1f287d10ea6099c995852b181229dc19b83b722fd066610d96ce829315840a480311df63c24a1b92808293158402784130b7a4d3424988e500ea2e0c59388010ffa19a4337882f10263c247bb8fbb029205be10d8e8e8293046c2b08239097205bc07896751f4a16440ab82fb0c1e1efc89c40b380f6158400487e5006202be593866f0fc501ee014804f0012112c03d8239082616cc057871f2d9e01d440087fb119a221c293844b01663c2405dcf2d1f76185c83f82fe81672c7490d907f1e5d02be7578b1d1da101ee004841d1e522c747d94045925a0b943fc40298012105c7908b1d1f1d002622c800904a607f4021840d0052011405980af0a8601ec71c8e170c2e38042fd93b3272e221c86790710dc21b0430b8887107a0af486790711112233487b826d2dd613dcadc9607062a132c26884cf0a2d02be05780b38052073a057c253015e02ca022d3dd04a500a622c81fd008600242068085055600a402280bb067a178405dceeb1dde2abc758404588b2010c16f82c1008a02eca9494b08177013c160844b1e7e509444488cd1b9a17aa022c4171f82179c2d24029855602cc00481fd081a094c01a804528420e1c1c681490a9e057c9d994b1111620a401486b91e3e03bc0cc40298a9e52c40af8417010a116402180292b0e02ec7394149871a50847b881491e890e3622c80431d6209aca5882e50a7a22e4af3825c870f094c05994210556112c00481fd081a09bc1c382c11ee2462442490f7219e2224b0b93590e7e14f412e4387855600240fe840d05bf116402182df1d950976220825c85bf112c32142ab85be00240fe840d1ea2057c9d988851eae201417c8f16816700240fe840d04a602cc1c6845900860e6c20b82ab070e4ecc443883d07be1b047198f212286100630b967a87bf105c15593b3110e20f4a178e170a863c821cdd6d30a8638021c6c0b3039f07f412981cf1c450e1e70585431df90aae2c08e38816702cc042800903fa1034155833d82be4ecc442880504f10aae0fe845900863b440fe80b300121034225845900863abc7598ea90a02003c15542df83fa11640218eb284f30dec9b4425d89b23a52059c00903fa11640218f511d96105c7c480b31f5907f6022825303fa00d43f08205812609720fec253008a00240fe80350fc20eb20fec0350fc219bc13c82052da6550402393dd03f9081633780350fc2460c9ef84171f0e3dac2a3820502e620c42794279806a1f845e840fd828a03f2129c0450012376422382531b3a09e42068dc52766105c44488851ba623346ef863d1b06096e12d942c84f3094c6ce854f0126360c0af8ddf274e221440282f91b71094e13c841704a640e46e942798cde377a129cda904a6375c26584590086024c6c18239088e105c6e9871f1bbe08dc24086131b7206fc13a8387239e1d0c35089ca84a7105c6e98459008632246468233847204cc047911729c216f43e5420f89023102057c459050e010cb69841727ba04a405782531ed507f604996d31c6634746908f87071a1492022c009008a20e422c828700861a249ee82df0d5209e20e9c82b03a50116004933d107222c49ee81fd01b611642be82df122a024c03d83fb15722ef4b1e8b250c36083c12686810d0a34ec69f80451ee5083e265845b110e22148a38811100a494c9cd80010016144c20e82991cea4b747b941fda7ba00d402793df18d2041401a93df030a024c20e8fa91c763c147b98fa11e5207f42b28e8a83ab154c2a38f9e820b47c4124839a815f156c344833c801302bc0048459008629d40ea8553020a08cc20b878d2ac2105c3448dd31bbe50b422493a70b662224466820e874336742a196d2846707540828dc5039f150c09541058aa6145408286890466073c02784130b660e843608449274e222446695650a5d0e8622594b126b2222446685eb1e5908ce6438d8308964d642008dde820b154c20b8f4b009e104c7ab85b3274e2224466810483ab11640218dd71e9e446420b8f87009e150c2098fa51c6e16cc9d395130bd5073e20b879c81b709248f8822f006a08cc1cd806700364b7406d416f81e20752097c03502d20e840728f7a815f02bc09781cf207205bc1269088839f11640b7824d10c905be8f88249068e0e6a097c0af001205bc0e780350fc2105c77e812f2da6179c1ef8525849a3daa1efc417068e1d2408f82730a763a0a097c0350fc24f7c0979088874300d49ef9264825f0e8433792eb1d1e0e84342866f0aa602a40928479090204bc9198fba8743154c0498205074205cc31c43a18e92154c28a820502e61b749758e8f070e39c2102c0350fc2225c8708a89082e3c820e7c0af006a05bc3f08009025105be057800910a605bc0e7841d049a3dca0e7c553068e1d2420e8ecd1e0a) (ReplayFast.packedGroup 6 0x1ec022818708b207540e2857b04f63c0c7828f0b0efa1bac3288ac2838b075422c804300121a6c5938031123e3c0478184030c323bd20c3c7e50062112c1f38187164e107447041878012116402181870a8e3c9a0c3c69b0f0d011603d8045038a1f940188186838b116402180090de2069622581a507ce154c79241a58aa63c02022c459008601ec022933d009e239436396cf030f2c9c2af8cf6808b1164022804280f701ec0c38ed100f6061c0048d9d268619f47594187801211640219343030e073c0e28ddf08b2010c11c80092d064d0c6d48dd71bb258bc6dc8dcb09961c7c11b81a50722364424082cb1321073e22c80090cd2061c02181c52d06073a0eec009087e116402183ef2c9615dc3b0906f1f7e1fb41d9878f0d961cdc242837e839f116400480a700864d0c6ec8de11b96151c1a641c58012116402193430333377c33a8dda830f11640048043268602bc0428da91bae377c2a986750cf2376c6f096830ae2592c6e5968725d63644240823705c20772057c009087e142a03dc44b00f6013c05784130b66061c0048ed11d5236747579343152a3aca0c3c04f082616f42d988e50012188c534845900864d0c11c86970f960f6415a826702f336a46dc93ff1bbd02be05780091da23aa46ce8ecd1d5e4d0c3158eb2815f002422c8043268620e203dd6d308b2010c00493432c5d00a601a93de8013002403d80291bba105c7c680af1c7a3edc2568f2a815f002422c807b050e010c767856100523774146844b08b6221c44287fb107a201445b8f2a80f700240148ddd00f63b3c0578fa3023a14742258fb71e5609d430c9356815f00247aa8179045e00e403d8ecf0ac200a46ee851d082e3e34027844b1a8a29a40c3845b083a02bc7d88fb90d7205247db8f2b01de3eac13a815f26d259d44048e8d104a1ca40ca418780123d54117807b1d9e00a46ee851d089629a444387fb00e63a3439495c31ae105e60048f07001200a46ee851d08963edc1f38f2a829b065432d84af0a51052620994b5082101ee0048f55082e3e34027919f001200a46ee84171f1a013c03d8fa302923eac23891991d190526004807b1f46154c7aa80291bba14746a28149029a3a34240943301ba2a9405793d88293145400480291bba3c1c01884171f1a013c2258f750e4e548c0578fb923320e442b894311d1902be22c822280f7002420b8f8d1eaa3514534841d04663ec2022c3ef0d5500a600484171f1a00a42a18e3c8053002422c8029050e010c7678561051a112c22d8009110e22144458811100a20a40228fb7001200a422c828700863b3c1608b0f20523eac0ab800100164bdc14c8e8c808b002422c8029050e010c7678561008a0a3404385c31f4650847ba82bf0b5e123c74640458012105c7c68035008a239c71e4045889600240148f07082e3e34146804f1f6e104c2d98a951e5500a600480351eaa00a43f0941280534fac004c045050e002420b8689005201ec024878d029200e40bc80af0332073c35c934d285a03842de81fd1d1e061c3fd8887276607147d6418780724a04a02818683fb15840778459050e010c05496750202055c179827d2349073e1d6819982f2073c2b08199269a00e435c80e1095a184c22484170f1a1164143804314ea01ac9d38b7d110e001c3fd887d00ee13247388113252a44d20e7c4170ac20e9c9d340af815e1f8a0c3cf7701463e92057c009008a00a403d814902f200e420b878d00921a2422494b7030e073c25681fd274e221c3fd92811ce202bc79241fd8ac205e20e7c4171f1615843178f20830f1a2422494b7082e1164017811516fa20742a7942d0b660e7a0bcc459050e010cb698ed102e312b475741498012011420b802900f61e340248459050e010c53a8689029205c40c3942d0b7a05e478493090ac220043ff8b8121ee1fcc41293b1039e3a3c0fc9275234a100479641cf8ac250b42de8049050e045406e94b30eb23e940ab8fbb234a0e0489c4199889200bc30041878fc605e60b88009008a00a403d8149095a1124022868900121584103417180120114014807b0292105c3448efd0ac23f245c041498092116414380430d123aa4b69930910021fec2098ed1119a221c2d984490c2619849248be10ef614f46068eca80f7105c719807b2072215203dc459050e010c7008e0b2bd60522022c07b009e011415c800908b205c404980431d66158445a8f57285a4e9c2d985bd110e22243fd88cd00e6486c73b826721d605e20b8c02900f601148d08e2280f700a420b807a808b00a429c8009008a4c243fd88870292024c2b093a71ead05262b093a71c7d01ee0c38e32808b0024014853900620ae422c80450166010c03d809304721c7c6538dfb02e2066471c84710291066611c8bd929a505c622c8043012638fc6538e2b062605261198e3681673acc0498e0080f700a422c804301262152022c4592da6010c1028029801200a42258689008a52dc03d856108962eb49ac8b7d110a0004402808902ae44c4792407b801200a40228561001200a4143844b010a11640b88b7c808b0a1c22c8043089609a2014c045005201ec11540af81463c6a03dc045234200a2022c459008a010c0048eb31df200c4b77850c808b00a415c8009008a01ec11c96a3015e02cc98487fb110e1ffc41287f9100a))) (q (ReplayFast.packedGroup 6 0x13c2218d4b1eae188c534934d08261774796837b092216ec85a81bf0b3a1b5412c87130eb63ddc30784750782085430883cf052102ee06580bb0047011408e855b001e105c00486231f1e3c24027803125e61ff43ff841d111a209442184110436122c74780f126ba11e445780228177032c00781870cd2011420b845900123e947c78f090ac200c40a680a71f5a3eec0af8f2d0bbe01d47d987f90ffe08e4402882501764da47bb82670d65053600784171f1e05bc004800f0c4629a402284171f1e013c78480cb0ac23cb42ef8fb31a9600c40a48fbb269a124403a87ff104a0454078819b078a120c7bb40cb80124d0c6ef800f834a05340228199030e19f420b85bf1ea2193c0658335009e001c0078013101e4fd414c848b1cee17b420a41a5834a112c0c3867d033207520d2c1870cfa19e40cc8f59029a19d402284170012188c53485bf1df233f43278f531b8a110c9a68f170922167412c91c31e9220fc08f8813043612e473b4199834a0664022844b03860f9c01881c525e61fe419a8f26838b06640e1814d08960f9c79241a58332070c22583e7030e19e47978045030e19d40a681990386002422583e71e5200c43348417010a188c5348f25034a3c8467592f3009e20043fe934d08261fcc446848b092612442dd85bd07d601ec3c2821b0cb20bb438680f108f2131a0e1c199082e112c77e821b2d9e127a0ccc009268601140a681870cf219a46eb8de1033258bc02781c31bb2032c19a8007001e004c40793f50532122c6c89247082a22b42dd81c88387013c11c8009268632343118a69269a104c24984910b7616f41f5807b0f0a19642f98713086a48ec0b5c74f09ba0d0c39e414d830e19f40a681fd02d505360b581c3001210fc0c38679008a105c225862314d2158410283e7006207147938f2119d63cbc027814d049e11ac208414d808a057c0c3844b1e3601d408d87f90ffe201443f8825029a0232102c16b0386061c33a8045082e06140428f031e0a3bf477a815f0472013c17c880710121fec41280731cd600dc03280ef01ea06540898b1682d705ac0e181870cfa011477c81cf9ea2057c1df416b80124d0c0b541c3839e070c0c3867d03fb112c0eacef907ce3c5a0e7c1c3030e19e433a844b0012188c53481cf009e23940ea83e7038a052479741d5809e2394004862314d23c140a48f0a839f070c20b844b1dfa0f9c79041c3838600240c3867d0cf24d0c7ac85690ec209720e1c1870cfa37140b5c1c3030e19e433a80451bb605ac6f041c3830e19f40048ef9268636a20c3c1d50386061c7ab81cf0386061c022844b010a00247d28ddf284a00d444494d121ee06247bb41cf83aa112c02281870386073c7ab80850012377c7d680351646057c7bb83c106f650f20e7c1d5008a061c0e18f5709a602141d6804f11ca002421f862314d2377c1bd8561006a2c8c2028f770ab2181c74741c383aa070c0e78187008a07f41028045040e013c01a8187089600242b084130b662a54792942529a2086c2908e70840f105c2258f871e420d84a124205ac5e0c746dc41fd88963d3c31d9424839f061c022844b001236a47808ef9006a509444494d121ee0baa0e1c045038614440e781c3830e01140c2808508b200240fe82050386081c11180351646158413f837b04560fdc2d4858317d108ae00486930411088e6e282c11bb1081e02788e5001210fc0c3844b010a188c53484d304fe0dec9a68413092216cc2dd8179006a2c8c20284370ab21d9ca1c95750c6a04f418b93ff17ce3044598835b1e35070e00481c3083a376c7a98fa9006a2c8c13796e7265a3dca0e1c205010a09fc1bd8839030a002422c80351646070c35683f70b522fba0e1c0090c4629a402788e5087e134c2028559006a2c8c2b481c2840b105c0048dd31e9600d4591856104de3dac30390571d0507f60c38045082e112c0048da91dfa3be401a8b231df63bd488b95b90b66211c4409564830f01140c38f0900124d0c2888dde830f061c0eac1cf0a2201120e7c045082e112c77e856108b6221c3fd8073043639aa0c3c009268658bc027844b082636e42d9827502f105ae00493432c5e013c646862314d205246ec8db90183057c92e407b8472013c004862314d24d342098493092216ec1f5830d0e2e183c0608658808b011403d844b1da23aa406ec3e71d5d011622c804300f6011406e823900125a0c20b818702d6073c7c78fa51eee1c7c984812700d23a3c3fe80ef08f20b2c19341cf82d6112c33c83e71e5e00c422c804304720024b4184170896592c13380751e4a3c8478d87f90ffa1c7c0938805102601a4738808b01de4e320b5c4590086002420b862314d205ac7c78d4b046505ae334844b0cf20f9c797800908b2010c11c96830c4629a41f787610aee24acb0e816b0fda073c78d418788b2010c0c380dd81ba07540fe8fb31f4a154c2ef8f2c83fb071406e41d5801219a422c804301ba07147d9868b1f760fbc3b085770fe216c43f6906f1eee073e82486ef06e50716225867507ce3ca206ec4451e11011603d8045038a116402180090d2e5a0c22580dd0062472424083cb155212cca9140dd88b2010c11c84171e023bf406e871f1cd50716004843f08b2010c11c968323922f643124187882e112c7848efd0fc200b424f40458fc6) (q (ReplayFast.packedGroup 6 0x1d9c0a486690cf23d643898569004d052603d8093008a1584a1685bd0b66015420b878d00921124004862314d2116c44388890ff6233403986631cee099c0fc9656818702cc02a80af082e01ec0498f4b0e82221c0c340b380aa02bc20b807b0126112402280090166153c78b8f210cfa4ecc1668b81110e3cbc77a81990ec21ce2059c0af00f6024c02a844901663c5c2b0816a816701ec0228055015e105c79093810f1a002421f80930c4629a478b8f271dea158427485dd092200e411a9249110e030c0cc40af88b201ec049804300aa003c05981712da5029e1e4825080f701540538045029202bc81c807b0a9e11240078e231c1605ae33e8b80829311640538043001e3802053c045001e015422c807b0a2a002434b80a71c82052471b8e170c3205ac70084171c6604742a0823900d615f423883491bf600dcb1981791c1614b4658873f262224fc361417980aa132c2a08619089200c497984f510021fe425087f310fe148c32d91da82d7003c70b804500125a0cb2583931c56099c705812724010526022800929e2116403d85150d2e029c02a800f1c2e39047058619006206fc0a48e0100ea20043ff882f0fe620948ed94ff066e49cc6fd8115001e49cc6fd84d90a9e382c6508ca5008a172407894b30336055c0ad810d103604fc0bf81d082930114004869703b902be02a8417008a003c0048e251c3219f4128832107921a4c725407b80aa11240078e39015e380420b8e33009e104c2d98179029238dc03d8e410cf252da03dc04500121a5c02784130b7a16ec20884910926003c653862314d201ec1f587850cb21c4c91d816b0da905e600784171c66385c22480451c4640e433e8a951c150526022800f00aa105c719804f194e00243118a69050e0524a7885391c8200c49698280815f003c71c8e1700aa011422c800900865a0c14383930a7200c40578e370e4e4bac0b484df00f237ec0bf88010ffa11e43f9881301721b14a7f40bb89022efc55240558176116402a8093008600241d080d702f200d422191f91dba150c8bb94d1052615f4095841715320f047b541798176015422c809300860e842248dc51bae19f4a128417038902ee9ee80bb034a01540498449008a00246e2867d082e374c9a6942d0b6636e4136956502f2233c01c86b9109e419437f81c2834b02ec004843f08b201540498043089201143118a690b4e17746468dc51b7219f413684171ba64d34274942d092216cc0bc9565007208d4467884f0386030e12a82da8177116402a809300860e8202ac00f1b06015405d8e370892003c22c80092686010c700867d284a222446684171c66013c20985b32aca385a05dc00908864f6a022c0450fc501f677e862b1e41015600780091c464d0c6c14045817619f422480090c4629a402a841700fa01143c681a501ae116c44387fb0e8201cc0618199059e39c20d2c0bb00aa105c022878d009201f40618039034a221c3fd8741033201cc0518e70834b01f40c380ba83331fec3a092811e35030e06180bb00aa105c0228efd095a3bd2061c07d0176015433e844909fd01f602a845901760a1c021800f2da605c470040558186069405d828700aa035c22c80430012066401a8443008a45dc8fc8edd0afa53441498a9907823bec7b9862b1e35015622c8043001e00243118a692da6331c7008d9d006a110c02a807c834b0694061c0c3107107166e98889119a096a0e1c67d0b9a372a0d2d3dd033302ec6d48ddb019718ac6dc40c3a0b6002205dc8b10126011642a800f801e02ec20b804520723e3a05dc7e3008b003c05d8085018640e420b82e9001e011417140c3801e02ec11a80090b46032c0c280390332492c12b81f10186003c00480bb0b4608d401c819904ae07cc0e381f10d6e171c30485cb0c15030e35c832501860404070934c8333003c05d90392c5d061e2b092488177107402280bb1ea605be2178f2881770114065800f0896002405d841d1ea6376c7d0867d04ae509446a8085008a00241bd80cb01ae221440293770002002c8ea888b1052221c408816f053239dc1b08e7082df3d3c74385af1edd035e0c2855b223102ee0078039001210746ed8257287101160078009008a1a5c1178cb10a5a00e405d92bb01ae1ae4988839681af003c00480450496168ca3581c70d6e1a5c11794ba8177003c065800901760114a788187045e092c2d180d722f61a5c658852d082e061401c844b010a428415882670d9a5a1c0b7810103be0a0435c938b1f2105369f888ac808b02ec00780cb082e112c042814d030e10747c58fa1009e40040b78863008a3ed20c3c1850012188c534811d023618cc69982cf1edd05be44388850ff62014872414d81760024007824b0196112c21f841d1a8215847948619029a05bc22d86690a0610620b7c08501764004545414d810a4004794844b1d1600bc47d40cb81965b4c00790391105032e22c80090086003c1c991a1267902ee004800f0726416c41c4045801e469c004824b045e021434d82b3056e0f6c18340238d364b82007c0cb0046011400780cb029a021405d81871e1216fc2ed93090ac21fe4402816f1f5a057c13c416f8ad209fc1bd8a72829b02ec0078f568197003c6ef8045001e02140c3866901763c247ab86050bb6032c20b84951f1d032e00484171f1e) (ReplayFast.packedGroup 6 0x188420243278b7616cc21c8567292e19a413784570856184433188cf101a2c3c0ab884122750c8618b8217222e16ec01c86b9269a0bec21c83211fea1b2c26a84ee864343647ac85630b7610e42b3842b292e17dc13f8db70c4209d4218873507ad085e18b821706410c962b996a486430bec6e24317807203acb6642ff87921c3c3be87bc816f03c405b42fb83760b868d0822f00721a8c80e94e5009a0bfa0ddd1a12d99032e088812905f6360c065845705c21a54a4b8dc50376445c86c85b3062e0c84b738807101620f4466942f1252370a190cdf31b7a0c7633d8a94862f36d41928db08377032c1708dc50d2a525c86c81bb0cf637820ddc26f08ae06ec6f18de702be0f24a1e41bb84de403c4038809107a227c0dd815f01da3782170c0cb1b8a0b841378457222e43642d98317063a37dc33d8320864b5b9c94389288643115c372431d8c2619c433188cf109e53bc6f0431784de115c6d98db50c2619c433188cf109e53ba170cdc50196085e6ee8dd30ce2184c1378047042e23449fb83b907921dec6e58de10eca0b8218ac3c911a1003610c8677001a000427340cb9bb637140658da8801b0864137867700190bee17d8d8280df136403743138ace2f8a187c037269a445c02791ad232e457c183c4891fed03ae9a6911727e2457c07542fb822210e4a6d82fa85ff0a7419994bc85d736e41758dd885f7044421c8bc729920bc217cc4570cd60df2178c4571ba636a46dc8ddb1bba445c13a866b07390bae0df815f124d0b9608b82cb06be470a171c76d087e0f94966838b071d0b8634f965a804f0cc45f186f320d6009a16fc6a323ba00d411c82df2039038e3e380e285bf019c025c04d0096161a16dc1bf124d009e0138534859b15d4b1a86fd061e06da004c0090f910b0600485ee857f002473342bd80125542158c0091ed90aae0048ee2855300246d0429b80123a6a146c0091ac90a060048f4c84f700247af427980123f3a12ec0091fb1096e0048d2484a70024694422b80123e62111c0091f09081e0048f94840b00247ce41fd80123e5a0fcc0091c6907ce0048e8483bf002469341dd801234aa0eac0091d31074e0048e9c83a300246ca41c980123e6a0e3c0091fa107160048f5c8387002475b41a580123f520ccc0091e61061e0048f3a82ff002479e417980123a4a0b8c0091dfd05b60048eaa82d70024736414980123932094c14902523b2205ec06127e202f2094c1490252031c6eb414982924f746ce40afac7a02ba0a4d155025302cc094812b80123b1a094d183022100362738295001a074c42441118012375206bc04f298d031e21e9670818710f401a93e708c60aa48d640b380123e4a057ce631c023aa475e865f1d5d01ee26c84db1c8501560048f22808b10e4269949709b63df2013c6fd0a65003e2b3843909a650ac299816d1db244fc2a68ccf24d9002600780af082e0154013856100f6024c02280091eae3e3c7d2942d0b7602cc74780370186501c2d182350d72176407786911eed030e022807b0092002401384171f1e02cc74781f9285a16f49c085050c4629a42499275226a46941d5901281670114013800f015e105c7c7807b285a16f402a8fa501261584017807326ba03c43fe84c92cea204c0ab8299013a030a02ac07b008a002401384171f1e50b42de85050092188c53480551d1e07e4ac1405580f601140138055001e105c7c793810166420c0578561285a16f414380f12cea13640ab80c3a34a55fc08840b3808a002401384171f1e01eca1685bb2702141421f862314d2177424886d50ece02cc26b8e8e8167134c03d80af0ac201140138055001e105c7c7942d0b7a0a1c08a807301e21ffcb3a882502ae066c8d283c904fa3eec2b496da815f015422c82870086009c768400f882e009c0078ddf0d823e3a03dc027001e38fa02ac027001e031c71f402780f6030c0138055089202bc06b80b30cfa12b49248b81110e01543fd8073008a002477a8e710b4608d42ec819881670154057807b008a030c9c0848b285a16f42dd804911ca009c04984490012188c5348f4f023a04a47a89083059a11c47ac8e77006e501c35c80b301de0bc40ab85cf234904a603d80931e2e18640578045018650b42de85bb27020124472800f0012188c53481490926124433486791eb204a429c8235173602cc38b86d5247649d4186874f0f06137439e83ab234904a603d80931e2e18640138f4f015e0114061942d0b7a012447280550012188c534803102524bcc0fc880124ea1fccb3d91a48253009c03d80931e9e02bc02a803125e61ffc42187fd111a047414d80d7008a030c9c0848b0b9200243118e77177e22bc8d980f109f6131c27182028187030c33e805508b201ec04980432da6009c22494b70251030e03d8093025502ce022823500121a4c3898b9a804f01ec02a8449001e02bc0598619004e153c0619381095a122c0b58539006201d440087f90ff61fcc43f888723b64ecc133865b2a6e46920b5c00900aa02cc03d80af004e030c2568093059a3d640228693270250b42de84170f1a1164021862314d200e411a86b91736038438b95830201030e02a841700f6024c7a5864f09464eca013c0b30c3201ec02a80af082e1e3404980450012188c53480c3285a4e0425685bb1ea213a42498491086e))))) (q (q (q (ReplayFast.packedGroup 6 0x79c120845715fe059c98488010ff243844668805205201048cc82ed08e218f49d28e8c85db4e9417641679e06335c66984711cd600dc8ae81670da10906780803104de34b469882411f461a547cf8aff1f4e19ec3be840e83cf001c6d48aff04de115c6ec8de10cf61df40f38db8858b011c0c380df0432001c6e28f4f15fe3d642aa8f5109961df41628f4b23361d32162cf5108ae1234291889d245a3c5a003c2c5000e0b6c1988c3726121fe440290351f523e2c238919b1d150cc616d8f051e060cc441d42db9f4230dc7804007819609bc6d48ddb1bb219dc265853f000e3774b66934d222e122c2d98caf23461df46f042c59b8a3d4c77c8f4f08363d2c8cd8e7727e63c5a10cc187008e0864137856f08c2076453984b3098229bc50780f90901086610c818701be011c4608aff274a3d646e286691eaa3d3c30982a10785086606f8187008e08641b882db23360b14100433b8876435a162d309186e1fe41628f8a85b715bc16d842f186e3ca216dd6cf06760b6a1b8c3730ade0cec240823704de36a41fd8ddd26e22fdc0ec90d68433037c0c3804704310aa634c8464843315bc6e2833b1df23d3c2b788c10cd21a9c0438031275e0f747a440078cee086422b806d0b2a40bc003837081bf061c02380df05510bb662b8faa81bf037c085c6a3047201a45ec84672c562494085428b8d46230206fc0df06fa0a2ca65837f07023ec47d482ed23363e2a176c4cb00da43c445c82ec87030e0429f919b2c36106c7c68f910b2a19ac387877d0e86189c44d87ba8703466c20d8f8886ff0cc4782437da5d6037a176d6412c363ed206fc37d29960a2c24083fb2c360e1c1bf82ed07020dfc24086730e1e037ca199447189d037e3a180df0b2a51a463742ed8cd2021c3099641054222e481982ec870f115c0368f0b1e063c1c73585550e860d2c2658613024611e49768efb026224f21c0ce8b08e23ea2145d61b1e02115c7d08f9f1f4e19cc3be828b1e490df6b0d837d11810dfe1c08fb886fb0df42b794f52d9e1204334837f070e021c30993af0542102473d4387810e0e067da8bcb1d210dfe7828f0b010e39ac2aa870f0e8611e4623946918890df6a7a961b1f4e3c047d1866d0c265b2c74388e302260f2c1f1963885530aa48e48373a3365b321afc1570dbd0aa60c394cb008e061c06582a91bb61a8ca4a961b1182377429e8481046e01b43098dd91bc219b43a189cb16950d0e0b486f5267214dc072c0e524cd0a6e1ff829a8553172411b84812c36511c2e483fb1bba31d46268de085371d0c5a54187830e0aa40cc816c830f010c0b88111030e011c14382b906860a6c1af81fd006e1f821afc29b2392171214dc29b06be07740a183e3006e1a342cc83ae86bf0ac415188010fe6470c02a4343808e02ca0c3c047022205c40f980b327e60152023c047030e0d0c1a6835b1d660d7c40395c3161d0d7e1e88ea886b715d40a28439006e03e48378aff00c25a74a2296d519c62c0a1a1c187008e0d0c766830f2dad0d0e8aa8186808b15d4269912300890cc68cd8342863b0cc47a942338872525c7be83bd0d4d061e0c3823302d9061e02181872392011a0c3c12b008e466402780dd8ebe2072023c187008e037422b91551d523acc1ad91170b664364769831d1d5d0d6e762903507a2201a1a7cf512cfe3d2a16dccd519a23be41208f0681bb010c0954047830e0d340f9834f030e13940948457008e037411c968317b21f72023c34f050e0ae40c384e50252011c119c4e50252066622b80dc808f115c119804707ce0662119c04f11ca08ca023c0470ad615dc22b820704560814336877d05160152023c35b02960f8c02381b702ae0b6c02a435b84720ac409082cb06b615ac0338391124a21b459a848d040d0d6e15882cb024204cc35884d927ae126c1c88b37094e2cd21a7c18702e20d3621c94da853729641154187830e0a6c1278ecd1d6618ac7574349a06a3dcc74588d3100d0b9e69d82411f610a6e754824fa2aa010a100c3431e09061e14382b90692061c100843f0eda1bfc1279313053604ac34e95430dee285a14dc24f0dfe1db409f84d907c64f5c0f6954f15f21bec2cb82f505cd0806100963d1d9a3b3ca4788b920660f32100c34d22aa08ac2ca948f03c3015445c90332385061e1a484e502520d6c1a782010562078414d8cdb10021fcc8e18186840304cc21f84d90aea1a74b1a92ff29c21d9c100848483c304cc26c923d087e0814339850b00aa0784103435b89ca04a41af8ecd1d7a3b3c1ad8e6286bf0d840fe835f03e50d8609984d90aea10e4b1a92ff0de61214237846d199e4cec90383ef0d4a5434a2987ee86bf0ac4115835b82422ca21a7c43f299204aa1a6d15503f90d261a48ea884031b3c23685ad04010d268aa81708687106c77e433da7ba032a064c45702e20154b778281152a03242d9911704450cd622789308663106c7a54327a85e061a190c15f0f565b9a18bd34123ba4792118c41b1e41085e35182310072468480f901d29ca119c026856d053a59ac38a94b88197375c0948111042e032a17fc54b0cee0bfa10bc2171b050bee9a6804f29d9085e17d8317042e168c11a8dc50d2a18242d994971bb25b9c40588cd125243646f04217862e085c88b85bb00721ae49a6843906420c9c7fa86cb09aa) (ReplayFast.packedGroup 6 0xe40f3923080670614042812900e2001c009800f0166077c021824b045e008c02b81dd011e01ea012c185010a04a403880070026003c1038f9f003215d47c4841b261e3ea200cc0392072035a009c013018e003c0c28085000e00640128ddd1f5611c474680f9233653949a34025804a00640c28085000e00e4009800f00da184c019823515fe40e4a72900d0036455c07c804d2cd60a7433480dd01f6132c29f80fd06ae02ea07ec61309ca3d2c5df829b1eb103ee7d782a11d11037630984e51bb2374c11b8de1044a0a6a019c185010a001c01c800f0066035e027934d222e46b41838060806700640128185010a001cb66831d030e0372012c185010a001c00991a1005200949a34029845e468401c8032804b004c00c80d70c2606140428007045e4684272800f00da03ec12380252d86120423c8123005247644478131127a524207dc0130032035c3098185010a001c8d084e5001e01b401496b70fae14fc265832308e2223ca4f8e82805300a47c440d7830a0214003822f234200e46e9841b1bb600ce57f901d203e1a8c8ab804d2cd60a7200cc01301ae00cc04281850252001c01c8013001e115c30980fb01fa042c00c823515fe5394806801b22ae21b4020804d2cd60a74334814104de2eb49fb877d1e5d05067a78f590aea052c1a79445059900660c28085000e04a4019801301fa03ec18e8803191e03742c882150031042e22b859f1ea103f60c28085000e04a407d8039001e03f4085823515fe5394806801b22ae03e4020804d2cd60a7433481411a1e344c7a480591cf50506309814104de02ec1ab900f27ee0d6428f81ea828339dc1a58f5882170614042800702161f5c535837904ee348a085c0dd063903ee01c816901f646b207ec24f1f3d035e7d18087264100ce0c28085000e004c8d08033048e519c06b84d91891035e3a88287057200e40f68285061246d2019c013010a061400391a1021600cca6387d7025a028402680fd09b21de2019c01306c23122014c41b1f51004e06b80430456004c30181708027010c01482b1030a01c409487490c26003c10384cb03ba01b400981f301f2050419c80550362055c0d140138a7e132c23c812500660b2c5a5801307e9035e06b82870085035e15c8281030a021411586130222003c103800700da08bc0db80b301ae0ac4123802508e207ca06bc53f09960c8c238888f03e6527c06b8222836f06140428007007204440ee91a9036e5a5c8da41b784560ac422b81f306961ee410288010ff204cc1f785770fe620140db815700aa09d42c941e784160a120f0c61329cd04be69f82e6820b10bc02a400f810a0614007812f29324f440828042825f0614042800f293202140c2800f006a010c0f087e1025d07860c28085001e010c9a1822b02e2184c0fe85950cd6078431441c18ce207020ecc377052501ee21f807a8347115c1da41998d1e21820b3c45707cd051622692bc8043047c0d14017802e008207bc63f09b5011613a8054801f059c06f8039001e0a1c13780430ade011411a8aff22ae118400d966b03b229ec25f8a7281cb010c2b78039009e46b49a69117223e11844609445092610ec353944f224207a2022c0450072039414380430ade09bc21780f7030e4d1c0a282f704fe3ca40f38f2e830f184c4018c8f0ce2443c2c8821500325ada07bc4e50ade120406e9347028a03dc7418f9108f2155455240f7883640d49f08e8a81bb188c05d841b1a7e3a2c01782e6808b00e40728287008603740228c4881cb0a1c021856f235a085423088c1191e10ec04340dd850e010c2b7826f007203749a3814505ee09fc53d8a73098612a425a8a0f14e229bc07b8ed881bb02ec20d915f1f4102ee6908d1d00b23a0a007c16701be003c06e84e501ca15bc10b8aff29ca3d6407c8555017503969758043072608aca0b822303e600bc23c812300aa09d403c88010ff21ff487087f3100a204cb2092a126ce081400881570ae2199a06ec0dd042e45547a740dd808602cca0b856b0d61003e15c80df02ce003c06e919b23520c7206ec0dd0ade00e4072831d009e061a0a2c43b0551039606e856f00da468407281451f163a2c017812300f220043fc90e121e259042648fb507de0d0a072d4f5234208bc2b7808708ca58340724145a34208bc309866b08363a0c150802f1f2213b4352960d1ed503762728039008607f4087822f03e6120423c812301ba013c8d38055028a08ac125802305ee08142aa870f16810516091802f09da19ac03c82b123261ff4123822c801f059c00780de808b03e40a280450465043e8d48042801f043c0b4831d045e06648e3800e833353d47d18087292d003e624862308ae134ca4b916f0cd2003c3bd82cd0226052c0cc8275230e231c3fd8420833339c4797834b1e3505a68aa91a11e9d043e02180b308d205a4355810f2bf9059e06f819902cd086634f87d0833309bc14380cb09ca00e4021856f033208d457f94e50036455c230966b01f2076411b848117ea12fc5fd4199ad9a0664890911683cf155427c40e5885a05a499c80e5146d059e15c80df02ce066681c804f007204442b791a1030f4d3488b91ad223e435c4609445092607a421d944f0d4d059e06f96cd0222085c6e240df800e011c0cc8ea8808f3674003c187008e037c10c8007058a)) (q (ReplayFast.packedGroup 6 0x4c00b8007010a00e402291a10116015c08e803327de3ec410b901d29ca0104077925b1f55015e04580452342001c042803327de3ec41708fa280670a1c15c822f04961a7405782b3056e015c36683d300660aba045c0450072004c00b800501b204740458217203a539402080ef24b63c9a06cc013000a011404582e11e49022e0098005234208c479440458116004c00b845700aa0114060c6190be1022e05980c129e2022c115400588ae0012060c1fd016600e406c804f0026022c1158017000e077406082b102160814387810f022a028c0f9410f840a158c125870b03ba10fc117810f2c3e05442818631168a10ac2c1410f83e603c409f866515c5042e125813f05c5030602a86190026022c115804501b2013c12580170236030438582050e1e298a060c1dd087e092c14382b900721a6c3b092170c9a135c30f81f3058e00bc0158079037a47fa045c01308ae0154002c27518d6001400085068097012c060810b0026005c0038457010a04c408e855702661a8c11c806701de043c01892f30ff21ffc402882503360ee415a82672d0e1b340458101008254c2087c13102664b6411c806701de1a8c3068bd92c560a1c15c8013002e01c400380850c46043c01b926301ea036e09680db04c504ce0098f0502ce3ca2098cf010262532c7d14131802600c46358f24821f155c08e80712d9e4bcc3ff8825032a055c1b240c1821e0d34087804b1e0a005c0988fb1205a3ca40608fa88263004c782803118d63ca2087c01301c2005a025c04b2996042e009817102ce0152070c17100aa00c492e91c302ae1fcc400913100f204540f9404b8b92012c01b810b00f7013c9f887568097004c2e48017000e0fec025810b009e4d3488b807b2d2203842e0858b21d2040435d86c900ba0ccc08785e9010e1a9452c876f1e163c043a185e280f7172400980170096042c88b96cf00ce08a47fb858b0d9e1aec242810f026204cc746807b1f4504ce52c866b0e3639aa098c08714b231ac77a410f887253e2085d3ef0b92004c20d831e809707cc115964f02e1005e025801300e2021406f82870572030c00b824b0d3a02ba00bc0c30216012c0098071010a037c00391a1045e0a1c15c807108ae02147678cc71d9a043c7628eaf0c26085c3518ec907fe09d476592632c56005c265927d048e473c3fc8199000a01e2096c2b3056e0e941f640af807e08bc0574017850e0ae4663822f05660adc36683a5002e0a140da83192791012e0098071010a037c003810b0186012c766410f85c23b32085c01300e2021406f800723425b5a07ec47903e5037634e916c8187001c09540bb89be4134a9040af856e0acc1d29687050a0c241ca93c880af0e94b4380568097468411780390095008e8e98f788027001c22b806d010a004c011939d019602bc6ce91a1042e0e4c6e98dd91bba0ffc0af848d0c2648aa057c0130186008e05780138046021400980bb23ba037c06e86a3006e40742338041299636e46d48ddd05d6470c2b690331bc222e4b2040fb87fe01b428c40dd804602ec8ee94cb1b72376c6d48ddd05f20bc206dc137067e4a544759445164258aa05dc01300460a1c15c800700da021401b8111025607749a1822b25ba0ac408f8749017620b41119579040e137c97b8135014205f40bb929d07da015413a8b3281774d0c11592dd05621d240b8811f0c2607f41fd85950cd6442410381350142137c94e8b488047008c05d8007007208bc8d080c300971a8c80e804b29c9030e9ce81ba8177008c057c00701b60442023c173220e2a22011c0130046011a03dc4791771008e003808500464d0c061808100f602bc10096c30aae02ec7c682731ed502eea21855704e63c6c17c8f7280f7030c16f4023a996021406f8d910aae36a427282370902001c6ee82730046372c6f086a507ca01ec11c8067056a5a1c366810080f737746d483fb1bb64dc43358c4a808f004c003811103e604ac0b893430aae08ac139824d0561008e08c929b112e4384b204013800e0214065833d01664d0c0618f871e4a3c047d182f905be3e82007c1050501001e0c28085008e01c40118043000e004c0078019274a01ec21782e908363ca203dc0230639009673b842f1ce1008e0098185010a011c0388007009a008c0c28085008e01c408780068047004c0238185010a01c4003804d004a003c0098185010a011c038800709ca120403d853f08ae092c036805503e608bc30c84790246008c945857b138501ee12584e503aa08bc1c9847900460694196857b21ea47cc12e40478026011c82d8047002601ec0078019274a5b32023c08500260614b628046811f0c9c782407b8086023c009800f010a02ec9ce807b1bb102ee0098185010a3364023408f80264d0c088404d84961a7411794fb27820acc1f483d900ae531c019c04d050900960c28085025201c40038033004a1c8c3eb80a1025a136494e9634804b004c0c28085025201c40038033274a003c012807b0032023c12a831d04de09fc528408f810a003c0098185025201c40038025006601ec13f8019011e09bc06e841b017600bc74540dd9f0e09940998a1e8177106c1a4408f80320c7203dc019087600e4125869d192e08bc014802315924f04b0682b310ce0fa41ec8057298e463c6918d4118e6353a02bc22f0496) (q (ReplayFast.packedGroup 6 0x94006807101b200140098e7727ce03c412b82591df202bc7a48f17177e0b92012c00d27ba0094137800d01b200140098007010a0104078804b272204047d18c491f0e19c402288d107923e9a025c0f104de003406c80050026001c0429255022604041908f9e80830094137800d01b2001400384571d1a3a1c9c886130ce25b0c74188d101f60f2474480451d21009600680131eaa4f7400980d9001a001400393911e960ffc92a81130c2639dc22b806d010a3d3c2408bbf0aae4a2c7a8813b1e9205cc44b90e104fe0decad9804117e9003606c809d22be021406c800d0096032c046809d004a0454190802f08ae02c47d4867708363e2488b85b31e4e4cfcab240b1822a3c9c90792091e060bec7c4409d811a021402580cb001a0364002800708ae0b7474380f106423e7c04e8c491f42445c33b85b3271e3e9c79283c90ac655940cd8829119d0276743802f261e4e3c29e8fa7079259540cd408d809603640098f4f011a457c7a8408d810a012c0658013000a39dc08a845702be583c02cc81f100a0dec046404b800a004c0038085018209bc01280f1020100960028013004a3642006c0d9000a004c042804b001a1394065802501e204541908059010e525c7d54059822a00bc13784570ce2427c5b8812d0ffa002c2d0881301620aec02c400d80960014003808505ba00340658e871a6234b402c8fa2801b012c13780d9000a115c2ab80e101e20c8423c81051bba0324b66800d222e013c01c85b30b56078401588c7119e0274408880d0b1a0a62082c02f23761fe43fe88051026590c81440c984de115c04286130ce2032410e8dd91b960414b63902927ee201c404877b228e209494d84fb0336378439f83b90ada1a7c3f641059912445c9a68493092216cc2de85bb03c2231c4649147104a4a6c0cd8de1077215b410c40e19d1a03246c840d9810a0384038810b01c20364115800503e6004c140855723aa0ac42d78821103e2044402865281c30364115800503e603c4009828104de001c0428111022a0404059843f01c207f433b8321040e10ac13f85f90411038608a828101c2088c904805481c340e4070410189ca11e42408a6f002e284a06cc25304b600140f980130502016408880d927ba02ca06cc013050200140f9825b04a60164088826f010a139408c8479043a1204158813b254d01f623c811901e25af4000c00101e2533a03dc0f1211a2912020c56d1eb1005eb48828306060bcc080400fa57e0882002c00f23ba0014007843b01b209bc0098085002e032c082827f00f63124020856700fa106c79492090226046c5f1876d1ee501f62698567224610ec68f807d236e11f4202407d9f163e441e485630e1e2fa482a8bfe8083021406c8017020a032c020841b02dd010606c8017020a001403d8c49010a01f406584571f163c847c48677008221c412a82d902a21db4a0f407b806e041403d407d81b2005c082808501960b6c087807d08363c143e78f2880fb01f47c5410f801e0c3c082c00f274a0012020c54b02be5b9c404882510e610bc78d4017801e001406c8013000e155c020803f020a005c03d96cc802f0214002803f0aae03642178f2908360ba488b93f1002e3c6c12a85f4820b021413f826f0d2a168c08282350bb2372c1e081d71bb24e3c6f083f70cf62fba082c5a3007e10bc11a85d9002e3c6a020c0d9010a086c0208da92d8e12ac814404181b2086c08e842f1e42041477a401784de005ca02804116dd04165af8b0c802f04741e08425280a20043ff90f7104a0a3a007c085001e01c408580d9000a003c95f82b103ae081c09a92f7249601540ab925d02e1003e06c81050221001600791dd001e03640098007021e04bc0028fa32b862c3c403883d010e09bc04294971e56186400b4005810a032c13784570ce2200c6478005025a164410a81e10b6617447949117010a182434f82e9062a3cba097c12f1f463c1cae1925d1e5504be04280cb04de115c3388803191e04b40f081310ba23c14018812e826302140658c8f08ae09bc338812d03c207fc2d982151006164405485c90c12182c168869f245209fc1c2412d918e233c46687fb109e4cbc9688076821f036400780130aae043c0968ddd02625b34099c04f029904c6338826f08ae01b4042823504fe36e440a85d31bc2164434f860913062ff42d995e30ada132c6ec412d81b210bc0648f2a821f0364087800d1bba3c1c61b8fb0801b03246d4800d1bb5043e06c800f021e377478393090ff2201481a821b1f19043e13784570ce203246d4810f1172211c80d9641052a16446f082150d3e16e4304410f900a40d410d8dd2819319c41378457280a20043fc88cd100a16840f09035044e16cc88b8d1c801f0214007807104560324085c33d0165032606c8013043a0ac4acf80c8801f004c007811081d709fc3e040d981b24774009800708ae021402580c101b23d3c01b810b06f63c5c30c80eb010a1a54a4b8f5102be0234403883d002d042e009804b0182036401b8f4f021603ae7a9841b01d63d2a085cef90d2a525c0e740c1802637140098457010a0dec0608f1681b3004c140404b80263714009804a815f0214045c4e50679015e75d80051d59012e7aa800500263c5a022c69f2cc500ce08a807302be1f143ff40178d6a091493940138096) (ReplayFast.packedGroup 6 0x1bc26f80a5004602846ef872d00ba3f947ba8557280a20043ff886b104a00847238fef02ae15b405d405d800a377c26f807710021ffc3f9886b104a01741e0809d02ae05f40bb819703d614f42ab8fc3224635b489a8132813b0014a90833721c60d743a48f4280bb00147bb4023813a008c7f28ea71eea155ca02908d0b5d008e43081550a2a01dc40087ff10d6209401180c30aae3a8c078805c81870f0443085af1c8e3a8c0ab87492b6a078a011cf831d02155c21180f100462b8204ecdf51bde374404e8d98814b001c0008439083200147db80050002003c003802700de377c04280a50ac61cbc7bb8077100243dc1438fbb21b23ecc3418188814b001439780770ffe209414380a5078255c474740a58ace3a04078821280df0004007800500de029439680c3000a038403b87ff104a391c0af8fac818700140618f82814b37d40648dee80df009c0008085014a00dc050813922622c6403780cd16d6039c91a840700c9029600280c50002003c00280570e5e029403b80f10ffe3a04752882510e9009e000800f000a009c2ab84e501de377c39694050ffe20940cd83c11eed03266e886571be1009e0778001000e003c0028085004e03d40648def1f061cb41e080770ffe20940cd81930a7a03840ab80ba819310e426c813924e62c6494a886f0625009e0008005004e055443080cb1d4503162a58fac814b0014397802500ee057c3ff8ea51ee220942d74027800e0004007802722be152c143809b01923dc2013c00722be0004003800f000a0214322802702be3a947b88df1078255c484687b8804f0a1c51c8573096e1f0a000c007004e10f482e8000804f000409b8027001e0294ab68287010a097c0758a1d028e047411e40a5800203d4050813705aa00dc04292c3004e03146ad80a509be4a548c6830d090e018a052c00520ca4d340528fa4818b000401b81370142009c007952701aa0314475836906d62874143808501d6295c53284f1047903160008137004e02140c184e11fea4d34040c081014b00147d680c51f1d017624080df15bd000600380b1000a3a3c013800101e2001402dc48101be284a000c0051d1e00140078027000202141438017014a036c06584df0902037c54b8a6f0512295c523836d00ba016c8b4957721d102961a0969f014a0ff2065c48101be2892000c007000202c609d92548003009c00780050196036c078800501c2037c058800124b502c60028feb1be23f740588f4481c3152c2ab8fdc81bf11e47d240db8e6204646f740cb800a3a8c6cc80bd1d49009e013800702a64952013c02702a2001c21c800f050e0214939913101b2032c1b390ab06262daa065c027000e49cc0a884390196159c189836f143a296c0c78a548197003c1438085004e09fc0a884d9252a001c06c9131087200142988b1929ee2dac12f80e92cb2032c06d83c903163d1c1358b1e81b72eec2588bc081970a1c042827f15d62ba41e482c2804f032c0038439001e0a1c00284d9027e036466e96d52d3e009c06d80f11d1d009e06c813f09b210e401340db99ba04fc26c84e5068e0214ade8b53021a0d8c1b38af115ca2bcc57a86d902ba1b8a065c0070872003c00284d9027e3a3c06583c901b237e40198fed004f159c01340d988720c92065c00f01e2032c08a8287010a284400b814714d9032e09f8a22813b047c2ab80f108f20272064c3c1050e3792061d40506a63dc2060c43d20b9027e01b80f5013e4904aa540bd86a65012058d35d083e2eb2057c56709a61264a15409d87822242036c0110531003e0028f5700da003c18b8006811b3e3c009c41b1f65003e0078013010300147d24013800a3edc00980070aae001402b939d23ba02047848e8f04e63dda036c01300af00146ef4041837e1fcc4098025048646ac14c4013802600147db40138026001c0028e8f022a01cc01987ff1f5a210c020915f1f49010674784e50aae11e494d848100822a92027d5851e4901062b68fba804b423c03b40138142001c002808500263d5c8d08f2d1f1e1abc30b83ff08a200747d2813922624a7c0ab91e8803b11440508005023a501407d81eb10021ffc7d6815710d6209426f966501763ddc2b680211f75004e15c8007000a02147848f5726121fe440280131f4a0d3418791312cba3e3a009cf091a9601c42728557023a004c7d983fb0b2a28ac31681371eed004e01b80a104721a8c80f9263003a036a007c0051ead002e08a802f01e2155c23c91bb26ba080c3fc87fd0ffe107c4028813104a210c0ac8299032a066c27d800b04e20c42003c1c9000b004c0028085009e04a403880df0082003c003826f004a115c76480571d9a19dc20d8ec5222e16cc75786192aca231c467883d101a0d5411f40579cc600bc01c86950b4608d45cd87091d5e1bbc75e81f5024206f49064013800a013c09480070026115c1348ece8027001c0098005009e015c094404f804a139424080070026021413f8005001e09bca068e62804b01048ee80248097495401d9361009e02f2020c00501850096002800f000e36742178eae801f001c00280131d6500362ab813520ae4afc22182b1023e2cbc007857c800b021400680710116001c00280d9001a0094020804b01e209bc009808527224e940808c4880974e449f38e8304ae39ac3e78e708083)))) (q (q (ReplayFast.packedGroup 6 0x293456385d11f4101fe8a1821104160bf4184804919de10ec897803920b606d42c7802b00fe095408384050c6e18d40fa849d017e3afc081886112b101fe01c82fd061229840f786b70c621be4913840480fb00040348e550002394c0a4828700fa1a6472c8e1d04fe18ac707807f04aa095c717831b1b1101fe1368a5080df0004034806f0292395434a807d80020a1c70e827f2b4d01be03693a52bfe35a46b581b91e2200d46f6930910021fcc27e40698cd201a4037846704f101be0008669261a004a034c00100d238dc143806f08863b740248035225e450c1ba8cef034201ce02f827d25665a42037c66922da09e2034c53d0cf60a1c02e80691bda02ac6b48d6b04f23f9c8978aff02ae07dc7748ea10e6603c4012406980d201b6000801280d319a49d1405d800238da02dc039037100f601e91368097137439a8404800f012c00340598c26016200ac6a900290166336919080332b44883949c802707e404980b30502010c00c80130256155c02c813b22ee15f424080fd03e6046459e40598086004c09581f303920444017909f10021ff43f9881300aa01b438840138256004c024801904560724309805504da4f2c4568207037a114c2658655239e50141ff81110a86088a009c281002600648ea8110803f0db46ff401383920164095855700b6132c10384cd0092188c009801f03964a0c13381f300aa07f423c80f1055a1d0433b82030076212403f8296803f047400480792506200413387f3011e19dc88a81708027006402c812b00b6132c10382c10992077400f82550072004c11a85a31ffe0b4c5b692750b0a442c29b929703f5007e00f812a80b7155c9ae81f280b3006409592bf022207240ee8037009210cc167801f823a007a02bd20f02d9006614082b100ae04ac11580550032072202bc28100ae0ac409585570782016402d844323f200d48bb8edd03b215f424080fd1849016e15883c1023e05540e8847901e2120456f809b16750166158812b0782155c02b80370222110c8fc91771dba15f40ec8a9880af01c402b815500b2070c73b802f00e611c43fe81c510260fc202cc2b100ae0af403b87ff104a016407185570b5e1dcc0bc405985620af403b87ff104a04ac2ab95df279d015e14082b1057a01dc40087f30092072402a8711009b06f4456402984da19c487090f70fe6406c14a87110b222e3a00fc171241e015200cc671293a55bcadc40138b4603fa003c0592721001634380ce800300640098001000a02148cd80071e121abc7c7845126121fe4402808902ae4572003c0070002004ca1380568027007c2728481000a02140098e8f01be00a2009c0072996004a00cc0010026001c0028085009a4e9404680e50031007e002805b1f49004e00f8012805309fc1bd8a6e803f001400080c70391004e02b80051f6e007c7c78081000a007c7c780010026072420d8fb30d46525401482392c1601a200fc05b000a3e940e4805700261cfc000919b1d1e007c03e84670a7a00ea00fc1c923363a3c06f8fb71f4a007cb0d8669019e3eea02dc00122aa001a00fc8c100dd004e009800700b6015c0438005003e3e3c02e80819eae00146738f2c80bb1a8c002808c803f021c000801f00ba466c03ec087000a3e94334800109023a3c06f8471019e3eb47dd869f1f66039478483fb03650176002801f1f4a1a9462c8fba80b7004c233800680270004002853d00fa004c33481c90aea15bc2bc80571f4a021c7d68fbb1f1e1d0c246816108e22ad47bb8e8f2106126c0a1809e802701f4000800500ba016c0e4857500ae02040008575000a3eb430a800500023e3c8e4801281033d5c7d28fb726063eea03ec007000215d4002805d00df466c6ef8e8f1f4a11c47d6405d8ade072202dc5790391016601a925523da06ac8ad404188f213ca01dc12308f23152019c6172225009e7d586491f45008e1519031064500860548479041d007e8aa8000803b03e401f814301e60b643a58ccd01a232cc00f8d5b0de606d41ea95891429000600280011da1003e23c8e62801b49540a79390801713642024001801600040028085001e415c8ee803b026a05fc0e38b2b04f609fc135800c801f00040058443001e001c9f393910102102c31a8462801f4f74005c00f0002001400580a1000e008c26f801d1f4a377ca0288010ffe21ac4128021271e3eea00ec43b0816184426f80370142001402b8fa51eee352c6a381372cca0b5494a8177061a083400e91171f1d008e007800500ae3e9405e8fac8017000400780070876001401184df081618447d28ddf1a923a3c16e8f2d0aae46ec01780f10016200402087fc804700147d28fad00fa3a3a007c00f068e1364000843f000a10640038023004e40b47478005022e3d5c6ef8f2d24123e3a013c56722464c3c21f8405068e532c9a6911708be4e3c2c580f70c6a0fdc180890f068a4de2011c0051f5a0014a658e8f08aa057c042805910ed003e26c8001087e001404284050c3a003c09c92732262106414f924f258649a423d847d08e641dc185828d269a02bc58c400f80020014003800f0ace49a47bb400f800a015c7d6800500663a3a000c00f00ba0f04013800700460004143800524aa04d474780f10902037c02d809b152d017600280011eed009e9ee80238002001c0078005004e) (q (ReplayFast.packedGroup 6 0x2f49c3908d16190036057808500de01f4006808d01e20d34016803d01720454017807500ae1ffc053882501b24e1c052403d807a027a006c0890172061403e800d00fd02260578085022a027c59480bd0072172420d80d700d102168af807c80f701ec8dd408380ba11e40574081a2aa01f2036c073000a01ba02ac00500e5013e04f8021800e00f402f401180221394a65806c80230014039802d000e02e4272806d271e027c05282ad017d0016002833b009d00160108ed7005a008402a8ed725d6020c05c800501020044057867f03ca0292008c00501023b5c04180b925d6013c2b780550a2a02bc04691bb08f21a0c1ee8010800b3b5c04180b9000a017a041d499009d001602a92eb1dae02bc23c8005014a011402740819dae017a010ced700aa013ca7a808100be15bcb0d944709ca0234052841b0e861554387806918ca46848cd8bdb0192008405740818516013a03fc41b00d1015676b805d22be013e76b807c809b10f40bd8dff2b26109c04c40138f1206040094043819e010a023c09f0192523c046403381221cac081820b0055006601980190fb60ac2019c06d0033001c9a18033009d004e1d98098800f027c04080dd00325b14039802d008e004c040800704ae096402a86950d3219041fb85a9009a01fc3a3808280ff01fc04d408384fe0dec5f8404d809a02ea03fc085011e0cd404e4055a2da0202026c0c301520cd4055404780e2022a01ec03d23ba01f201ec07d087a00f4b388072807b00f402d807d24aa10f400c804d017a0924a118557015e00b405f80a70ce2011a026c0af0aae09cc09d80a6807b01f409e925480334f9c03e401584a202fa008c0a70e4e020a004c185000701b40018171001200f40884009800605c4095800903e601f40498281007201240e480550c3209b400888010fe6013411f4011a80a00640594009825601f40498281000605c401c81c9001211dc08a802f00fe033400882b107820e8c03c867710021ff40fe87f31026168c11a80550c3202dc11f40118c4611dc12a805500fa024c14080cd005e045401c861900f220043fe90f70fe6204c065823f042a00440de801480ff00bc095811500fa024c140800302e200e40e4800908ee08ac84f88010ffa1fcc409805500521c44164957c8033077403b811b01460ac2001c1cb025601540678281003207cc0018111022a0222001c00300fe01b200cc01920ae01b200cc05500060024095811108ee01f49e5820709ea02cc939833705de0062067c09300f9000e03e800301260a0200cd4ff0391000e00181f3019e006482b80b28033033c00181f3026a01f4896801908863b7200cc12b040e1514158800908ee08ac00c81c8819f0ac40e5812b0222046c06740038256002423b80f105620b2c08b80031026208c03e83c1243a064a067c08900a9032e0e4822b019a0a541488677019607f2066c1c904da0152065c5a307920f0410285d505610006000851c8193000459240c78002329a062c0011945030e0008e14817f000470b40bd8002382a05dc0011c1102e60008d82815f00046fd40ab800238b2054c0011c61029e0008e2a814b0004720409f800238fa04ec0011c95026e0008e20811f000472e408d800238ea042c0011c25015e2a586d28013015403e809300120a0200ad3c70171002603e8093008604ac00480850392081433d80a680130214036807d0126010c3c88009045604ac0e496ef0e8209b412888211092231c1e083c707760a5415895630ad2005410385c9220607fc02b8171006251e4ac2405784a6096c03e8093008604ac0e59527043e07cc41981152816056c42e400980da1364042807d0126010c21f8761053e1bfc28482b1057e14f4095807d0126010c00483c10da6074c136803900fa01243a082511042212414740098012015c03c87ff104a16bc0b5920f03a502260b8920f0391015e02b82aa810b0444040c035226e01b203fc4410bf901f600081f880b3002c02d866900b2119a039c0011c0101be0008e3880d30004719405f800238f202cc0010cf615cc720400b80b6002c016c0011c45002e21c912f2286457c230846302ae099c2b986691eb200b47608d011a1203b400588a10c22286a016d155057206e40fb802d006a017c73b8eb31b8a10e4230915f0ae63d64231914304ce021c08a80791002233402c8f5080bf10e42308573274a511c15c81f722be524c7ac9155009233bc8a18f530e1e3d4473b8eb30efa03c4588969104f9016e0098f4f0002024c71b404f887601246779143006a0dd40394033a25e012492a8035033a0dd402f401380260174024803300720dd4031403380ba00cc7d080490c460a1c8a18cef04fa084488b83fb0cba16d45de8ac48067012433886130c460a1c036914306ea399413380631e6e00b412f8a610d3e013c77b8daf1e1a3c4c019874104a2113c3cc9500809f375c98488010fe6013a009c06f00263f8402d8f110c563d0202dc07d002609e46b58d6900b5004e000801300fa0124034828722860dd4677929704fa084488b807f0102297c7d085b50cb9020621d80692b2e0a1c0409143009233bc13e8211222e0bd41ba843b010a1a647d0865d0b6a292c56285e50e422b3a042cacd149a191c56383050ba24bd45434081a2860124677827d04220dd431b8635159a) (ReplayFast.packedGroup 6 0x2ad42508aaa80570ccc03340198f2200cc00987190032118c0198695007600f200cc7910e3a0ccc03f800e802b00cc0078791002a4334a3493a5009e01fc3ba4015809e1e440078013002a034c84e836f004100563c8800521462372007c03b009e00543c8800f002215fc00c8099153100662aa804f0ac61524773400f802a004c0078081001e006402787910afe225402086e9219a48a41c1836f01a211b423f401f8056082c04e4019801e1e441a8878b085a4042007c00f0f22006400f800a8033003c3c8805f0015003e027879100320e0c024804f0f22011c042800f079222545118a99219a06345084047809e12045568a970f4a2a9200cc04f0f2200642bf804180822a8454f8797153101060208add0f622b0a020c7990f4a2b0200cc01f00bd004e0098a67003229543d187990f4a1e7c5308a6514b6298c854950500cd006602a80158f22011c00a805680271e4400980550f22010400c8a548083013c019805914c2117452d843b0f6e1ec40204059809e00cc21d805914aa1ed43d7804194c60104532405980aa1e4400cc019008e015e195806680ab1e4400280550016299a02ac04f000a015452d85551f3e1df47d2405580aa298c3cf8a55035e1314506405580aa29840028791245251dc6b78a5303e2290452e81cd1e061df478440558f2a1e6c3d18a6514c651bc52a402180420424048401f809e001400f405180763672027c03322aa00bc04180430096027404b830900ce01ecb48404d84161d5cb48402394b628340c88a54801b008c0148035001a4d22023c093008d0056049801480970bf4017809c809300442bf403b805e010c01a8083012e00ea021c02f004500fe01d8b95007d007e00f81548027004c1a8401d8e0a0072020c7bf054900fe0178060807700bc03140338086000a016c02f00c900661d480158652011a009c04b0025002e5d8907b00590006024800100160162000c011000201a402a4001809e000402b805100b20ae401a807c8003000443f805d02ae0b5c01d807508e20132000c0010022013a000c00100ae223c02882b90d7e01ec0264001911e016400a80010022013c00c808b018201348ec811900d6015200cc011009e01649cd804100aa509c026401580b2006400a804e8033006447c80590a7e00cc33486990d2a022401f80490e8e1542019d16d00b1001e8e08006801b003401980068027004c003409d801a1cac003400b801a002a04dc6d7000d007e00f8006813300344b64097801a450204ac00d17a5024e28d80068123395c003408fadb2001a046d6f9000d022e0068f48811300347ac4085801a2efa041ccef000d02069e5800680ff5924003407d8372001a03dc1f7000d01d6197800680e747f4003406f909a001a036d223000d01ae474800680d33afc003405f9a32001a02ed12f000d014e029800680b300341404057801a371202ac00d1d6501460068cfc809f00347a8404d801a39da024c00d1ead011e00683f8808b00341f9403f801a3d4a01ec00d04c100ee0068f4a805f0124003402d8132001a014c095000d008e04b800680430594003401d86660ec200dc00d04bd005e003805102ea025200ac04d000d00460068010801f003c7644011ab1a001a006c093000f01f400393a5002e0232003c0070036005c016807d069a0232003c01b000e003482b80b8801b005c046801b00220a1c003807d06b601cc04f800d00b202941e480148037004402e40178b92106c0348133000d0046008804f01710046008801700be006c30b80be803706140368007233601a422683ff0a7e132c035949f0852223c44f8323028a0d7c053401780be005c039801100be01ac05f861700fa4684034822f000e106c00d808d2ca6029c10b957b00dd005e03980bd0062047403c880121c21fe4008806b002e01a41ff801d013e5714b20803d00dd007605e8031023a01e440090e1008d005e00380370fc2011a008c01100be005c003803700e603e403680c7018a02f4265853f0046029c0a180a129aa007416a848723a10076003814301f200dc050915d2cf2535416a81632b5e474200bc01100e6139400b801d000d005e008805f00da143c053401180d6501440087f921c223343f9802d00be02fc21186170022172401e806f293e027ca1784530381004602f8617280a20048708007011a1a0ca6c8da50192029c01f82d90052027a003c011000e0172008c07d00420044231843b08ce15b4017805e8023005c0088020802f02bc03e803b004215b435280050a2a001c23c848100da155c0788afb002e0dec5fa403b810e00be0578479005e00ec010851500da0294046855701e24a6c38788930836223403482a7098d00ee010803d00760114000804500fa532c01640458042001403980af009e02e4017807a8077008401d803d80fa0114052403b807a02bc02780b90aba1d0c01d403d80aa0086003802100b900be03e81130246495405c4021800e020c057809f00de14fc2658021269e02e2003c007010201ca006d0d900f9001e0068085015e017c00380b9022a01bc017808d01e200f4017808d00fa532c04f80070172045401680570cee029c09f827f06f62cc201ec05f00fa1a7434c809f005a02949c382ff1146209a017c07d0d2a001c05c8115069a03c40168057014e1db406c8399014a))) (q (ReplayFast.packedGroup 5 0x398a001c001007e155c00180768003004401d8dd9000a00fc0108ddd099600046e983ff089a1dc42eb889c80030174021803d00020014646934d222e03a424b803300561af43678039000e002c11d87170b11001e99380428007423400140058002008c01380168003010c02e8001001200d4006803280030174021800d0002005401c8032800300fc0178001006201e43ff8825000a004c2ab8002800b0014003801c805f00bc000811d006d00fe0ab805c807b00bc04140378122004a019c04b007d00b6025807a8057012c5e24029809e18ca013c6990065008e21d80328007000c0cb4021809e375a00fc04f1f3d000602780011f4d00760008e908037013c699401788c600ca00ac0011e15002e34f8032801300046f0400380060024005802f006e010c050801e801b00046a7400b805e00340058015002d006602780f11d0d005e0178003030a005cb48809c802f013c00c8481002e006c4814019802e00bc01480430016012c00181850032013c459848100060ee400d8a5314ae02141e08a0d004602b43ea95171cf50066b48801c802f000c0c28039008600bc041809d012e0134016400b8002002c01d8de08017000400580111f5d002e0008e91009e00046554005809e00047d380050015000e0348002801711c47d740038256002c02780030086099c017802900963b246638ecf007e01ec01c8e631d5246ec40087f32b0a3aba001c0030162367200ac43b0d32118a009c0011da5000e0278ebd00060144007812700e200bc021803d013a082ca5f802f1159003e0278ec88007000c005c0010876118c34c8ed28003013c0098791001e00140008093002a12040058377033e06a40d68045011e1292005c001001e002c019843d00de069c230400b809e00542408001001e001400c800b046e28940278d911bae012c0928091002e372c02983e08017013c0078005002a006424080010026009c7cf8e870a92002c01083ca80171e44049809500160cac505400b809e00147cf809300961e44039808d00163e940d38b46804f013c00a8481001e00140138e89024617fa013c00f0002004c238802700430d8c0104027802a0004049800f0f22011473d81db22ae39aa00cc04f1a7234cc646847119710056003800e8003003c00c842d00da013c0198019005611740078015087a10ec00080050902009c3438ad5125e00143c887a71552166c91484bb0f160e240d58a18804f013c0138ddc8057003c3c88005002a002c0204019802a003c002879106a202d40078033002a0064231804f0dda1e44002803328ee00ac3908d730d2a445c043809b008e1d0c02d8fa4808f) (q (ReplayFast.packedGroup 1 0xb2002c069000200a408e8cc70059000e003801100d200040018cc71d9611c4002400780d20044000803f0036003c00f854b005a00640124005805a) (ReplayFast.packedGroup 0 0x300d2000401480050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37314 : (runProg 6 (evenMask 217) (s37314,get4 s37314 0) p37314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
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
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h68 h72 h77 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s37314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z4716,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5570,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2688,(R (R Z7072 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3668,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z4826 u8 8) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6046,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2871,(R Z7246 u119 119),Z2871,Z2871⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3980 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1387 91),Z5026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6460,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7525 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4396,Z770,Z770⟩,⟨Z1545,Z5356,Z1545,Z1545⟩,⟨Z2485,Z6887,Z2485,Z2485⟩,⟨Z3234,(R Z7703 u119 119),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u4 4),(R (R Z4755 u8 8) u72 72),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1880 37),Z5677,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2748 u85 85) u119 119),(R Z7106 u85 85),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3755,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1232,(R (R Z4858 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6129 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2903,Z7280,Z2903,Z2903⟩⟩,⟨⟨Z688,(R (R Z4036 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1421 91),(R Z5089 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z6535 u34 34) u98 98),Z2401,Z2401⟩,⟨(R Z3103 u108 108),(R (R (R Z7588 u34 34) u85 85) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z807,Z4464,Z807,Z807⟩,⟨(R u27 Z1572 27),Z5414,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z6938,Z2578,Z2578⟩,⟨Z3272,(R (R Z7755 u34 34) u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z88,Z88⟩,⟨(R Z1066 u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1940 101),Z5796,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2794,(R (R Z7136 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4887 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6298 u85 85),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2935 121),Z7438,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z708,(R Z4256 u22 22),Z708,Z708⟩,⟨(R u77 Z1483 77),Z5162,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2437,(R (R Z6556 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3160,(R Z7620 u85 85),Z3160,Z3160⟩⟩,⟨⟨(R u1 Z842 1),Z4592,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1620,(R Z5461 u22 22),Z1620,Z1620⟩,⟨(R Z2642 u119 119),(R (R Z6969 u85 85) u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3292,Z7782,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3577,(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R Z1145 u85 85),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z5848,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2827,Z7191,Z2827,Z2827⟩⟩,⟨⟨(R u91 Z548 91),Z3866,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1354,Z4914,Z1354,Z1354⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6386,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u57 Z2951 57),Z7463,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z747 u13 13),(R Z4316 u22 22),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1527,(R Z5326 u22 22),Z1527,Z1527⟩,⟨(R u44 Z2453 44),Z6618,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3198,Z7674,Z3198,Z3198⟩⟩,⟨⟨Z920,Z4652,Z920,Z920⟩,⟨Z1644,(R Z5507 u22 22),Z1644,Z1644⟩,⟨Z2660,(R (R Z7000 u34 34) u98 98),Z2660,Z2660⟩,⟨Z3308,Z7837,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3386,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1770 36),Z5576,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2696 u100 100),Z7084,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z322 u8 8),Z3694,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,(R (R Z4836 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6062 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2875,(R (R Z7252 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z3996 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1391 91),Z5038,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6476,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7529 u34 34) u98 98) u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z787,Z4416,Z787,Z787⟩,⟨Z1549,Z5366,Z1549,Z1549⟩,⟨(R u121 Z2516 121),Z6895,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3259 u119 119),(R (R Z7736 u34 34) u98 98),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1021 68),(R (R Z4761 u8 8) u72 72),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5734,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7116 u119 119),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,⟨Z1240,(R (R Z4872 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2229 44),Z6134,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2908 u119 119),(R (R Z7401 u34 34) u98 98),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R Z692 u13 13),Z4060,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u91 Z1425 91),(R Z5095 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R (R Z6539 u34 34) u98 98),Z2407,Z2407⟩,⟨(R u57 Z3117 57),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z815,Z4500,Z815,Z815⟩,⟨(R u91 Z1586 91),(R Z5418 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,(R (R Z6949 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3276,(R (R Z7759 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1133,(R (R Z4792 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1961 37),Z5802,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,(R Z7143 u119 119),Z2801,Z2801⟩⟩,⟨⟨Z501,Z3822,Z501,Z501⟩,⟨Z1307,(R (R Z4891 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2276,Z6318,Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z712,Z4272,Z712,Z712⟩,⟨Z1501,Z5181,Z1501,Z1501⟩,⟨(R u44 Z2441 44),(R (R (R Z6563 u34 34) u98 98) u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3178,(R (R Z7633 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨(R Z878 u85 85),Z4605,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1626,(R Z5478 u22 22),Z1626,Z1626⟩,⟨Z2647,(R Z6980 u119 119),Z2647,Z2647⟩,⟨Z3296,(R Z7789 u119 119),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3596,(R (R (R u68 Z193 68) u72 72) u100 100),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z1150,(R (R Z4813 u8 8) u72 72),Z1150,Z1150⟩,⟨(R u57 Z2067 57),Z5853,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2859,Z7196,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z557 91),Z3875,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1358,(R Z4952 u22 22),Z1358,Z1358⟩,⟨Z2339,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2339,Z2339⟩,⟨(R u121 Z2973 121),Z7476,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z754 77),(R Z4344 u22 22),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1531,Z5334,Z1531,Z1531⟩,⟨Z2464,Z6662,Z2464,Z2464⟩,⟨Z3202,(R Z7683 u119 119),Z3202,Z3202⟩⟩,⟨⟨Z925,Z4664,Z925,Z925⟩,⟨Z1649,Z5535,Z1649,Z1649⟩,⟨(R u36 Z2664 36),Z7010,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3312,(R Z7842 u119 119),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R Z4740 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5582,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2700,Z7090,Z2700,Z2700⟩⟩,⟨⟨Z343,Z3743,Z343,Z343⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4845 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2207,Z6081,Z2207,Z2207⟩,⟨Z2879,(R (R Z7256 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4016 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u27 Z1395 27),Z5055,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,(R (R Z6494 u34 34) u98 98),Z2380,Z2380⟩,⟨Z3074,Z7554,Z3074,Z3074⟩⟩,⟨⟨Z796,Z4435,Z796,Z796⟩,⟨(R u27 Z1554 27),Z5384,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R Z6907 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3264,(R (R Z7740 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R (R Z4766 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1898 101),Z5747,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2780,Z7124,Z2780,Z2780⟩⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,⟨Z1249,(R (R Z4879 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2233 44),Z6166,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2915 57),(R (R Z7421 u85 85) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u77 Z700 77),Z4096,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u91 Z1429 91),Z5111,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R (R Z6547 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u121 Z3137 121),(R Z7597 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4524,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5431 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),Z6954,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3280,(R (R Z7763 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1971 37),Z5812,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2805,Z7158,Z2805,Z2805⟩⟩,⟨⟨Z508,Z3830,Z508,Z508⟩,⟨Z1331,(R (R Z4897 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u37 Z2290 37),(R (R Z6361 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z716,Z4292,Z716,Z716⟩,⟨Z1507,Z5282,Z1507,Z1507⟩,⟨Z2445,Z6578,Z2445,Z2445⟩,⟨Z3187,(R (R Z7647 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z904 u22 22),Z4616,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1631,(R Z5493 u22 22),Z1631,Z1631⟩,⟨Z2651,(R Z6990 u119 119),Z2651,Z2651⟩,⟨Z3300,(R Z7806 u119 119),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1160,(R (R Z4818 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u121 Z2102 121),Z5859,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u44 Z578 44),Z3881,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1378 91),(R Z4963 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R Z6430 u85 85),Z2348,Z2348⟩,⟨(R u121 Z2977 121),Z7482,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z759,(R Z4355 u22 22),Z759,Z759⟩,⟨Z1537,Z5341,Z1537,Z1537⟩,⟨Z2471,Z6678,Z2471,Z2471⟩,⟨Z3206,(R (R Z7692 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z931,Z4680,Z931,Z931⟩,⟨Z1653,Z5540,Z1653,Z1653⟩,⟨Z2674,(R Z7029 u119 119),Z2674,Z2674⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4747 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u36 Z1824 36),Z5636,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2716 37),(R Z7098 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3749,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4852 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2220 u108 108),Z6110,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2899,Z7267,Z2899,Z2899⟩⟩,⟨⟨Z684,(R (R Z4028 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1400 27),Z5077,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z6512,Z2388,Z2388⟩,⟨(R Z3099 u108 108),(R Z7570 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),Z4448,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),Z5404,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,(R Z6915 u119 119),Z2563,Z2563⟩,⟨Z3268,(R (R Z7745 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3515,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1034 68),(R (R Z4777 u8 8) u72 72),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1933 101),Z5751,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2788,(R (R Z7132 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨Z1254,(R (R Z4883 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6196 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2931 121),Z7429,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4120,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1469,Z5126,Z1469,Z1469⟩,⟨(R Z2433 u103 103),(R (R Z6552 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3144 121),(R Z7606 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4540,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,(R Z5452 u22 22),Z1606,Z1606⟩,⟨Z2618,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2618,Z2618⟩,⟨Z3284,(R (R Z7767 u34 34) u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1141,Z1141⟩,⟨Z2011,Z5832,Z2011,Z2011⟩,⟨Z2813,Z7162,Z2813,Z2813⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1350,(R (R Z4901 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6366,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z729,Z4305,Z729,Z729⟩,⟨Z1516,(R Z5314 u22 22),Z1516,Z1516⟩,⟨Z2449,Z6590,Z2449,Z2449⟩,⟨Z3194,(R (R Z7651 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z911,Z4632,Z911,Z911⟩,⟨Z1640,(R Z5503 u22 22),Z1640,Z1640⟩,⟨Z2656,(R (R Z6996 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3304,Z7811,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3620,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1182,(R (R Z4822 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2130 44),Z5871,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2867,(R Z7236 u119 119),Z2867,Z2867⟩⟩,⟨⟨(R u68 Z602 68),Z3887,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1382 91),Z5021,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),(R Z6446 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z764 77),(R Z4368 u22 22),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1541,Z5351,Z1541,Z1541⟩,⟨Z2481,Z6698,Z2481,Z2481⟩,⟨Z3210,(R (R Z7696 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z935,Z4696,Z935,Z935⟩,⟨Z1657,Z5555,Z1657,Z1657⟩,⟨Z2680,(R Z7036 u119 119),Z2680,Z2680⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),Z4720,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5571,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,Z7073,Z2691,Z2691⟩⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1199 u119 119),(R (R Z4827 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2166 u108 108),Z6054,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2872,(R (R Z7248 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z3984 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1388 91),Z5029,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z6462,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7526 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z775,Z4407,Z775,Z775⟩,⟨Z1546,Z5360,Z1546,Z1546⟩,⟨(R Z2486 u108 108),(R (R Z6891 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3240,(R Z7721 u119 119),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1015 u4 4),(R (R Z4757 u8 8) u72 72),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1881 37),Z5691,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2753,(R (R Z7108 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1234,(R (R Z4868 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2226 44),(R (R Z6130 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2904,(R Z7281 u119 119),Z2904,Z2904⟩⟩,⟨⟨Z689,(R (R Z4040 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1422 91),(R Z5090 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R (R Z6536 u34 34) u98 98),Z2403,Z2403⟩,⟨Z3105,(R (R (R Z7589 u34 34) u85 85) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z809,Z4468,Z809,Z809⟩,⟨(R u91 Z1580 91),Z5415,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,Z6940,Z2580,Z2580⟩,⟨Z3273,(R (R Z7756 u34 34) u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1067 u22 22),(R (R Z4785 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1941 101),Z5798,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,Z7139,Z2797,Z2797⟩⟩,⟨⟨Z497,Z3817,Z497,Z497⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4888 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2242 44),(R (R Z6309 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2936 121),(R Z7442 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z709,Z4260,Z709,Z709⟩,⟨(R u77 Z1489 77),Z5168,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2438,(R (R Z6558 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3172,(R (R Z7621 u85 85) u119 119),Z3172,Z3172⟩⟩,⟨⟨(R u1 Z849 1),Z4595,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1621,(R Z5462 u22 22),Z1621,Z1621⟩,⟨Z2644,(R Z6970 u85 85),Z2644,Z2644⟩,⟨Z3293,(R Z7785 u119 119),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3589,(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1146 u85 85),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z5849,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2829,(R (R Z7192 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z550 91),Z3868,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,Z4918,Z1355,Z1355⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6390,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u57 Z2952 57),(R Z7466 u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z751 77),(R Z4320 u22 22),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1528,Z5327,Z1528,Z1528⟩,⟨(R u44 Z2454 44),(R Z6622 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3199,Z7675,Z3199,Z3199⟩⟩,⟨⟨Z921,Z4656,Z921,Z921⟩,⟨Z1646,(R Z5508 u22 22),Z1646,Z1646⟩,⟨(R u36 Z2661 36),Z7004,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3309,(R Z7838 u119 119),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R (R Z4733 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1773 36),Z5578,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2697 u100 100),(R (R Z7085 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z323 u8 8),Z3696,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1208,(R (R Z4838 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2170,(R (R Z6063 u34 34) u98 98),Z2170,Z2170⟩,⟨Z2876,(R (R Z7253 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4000 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1392 91),Z5039,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,(R Z6486 u119 119),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7530 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,Z4420,Z789,Z789⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,⟨(R u121 Z2525 121),(R Z6899 u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,(R (R Z7737 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u68 Z1025 68),(R (R Z4762 u8 8) u72 72),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1890 101),Z5735,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7118 u34 34) u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,⟨Z1242,(R (R Z4874 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 Z2230 44),Z6154,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2909 u119 119),Z7403,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z694 u13 13),Z4080,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u91 Z1426 91),(R Z5100 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R (R Z6540 u34 34) u98 98),Z2414,Z2414⟩,⟨(R u57 Z3118 57),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z816,Z4504,Z816,Z816⟩,⟨(R u91 Z1590 91),(R Z5420 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z6950,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3277,(R (R Z7760 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3548,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z4794 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1962 37),Z5803,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2802,Z7144,Z2802,Z2802⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1324,(R (R Z4892 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z6332,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R (R Z7448 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,Z4280,Z713,Z713⟩,⟨Z1503,Z5199,Z1503,Z1503⟩,⟨(R u44 Z2442 44),(R (R (R Z6564 u34 34) u98 98) u119 119),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3180,(R (R Z7643 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z883,Z4607,Z883,Z883⟩,⟨Z1627,(R Z5480 u22 22),Z1627,Z1627⟩,⟨Z2648,(R (R Z6982 u34 34) u98 98),Z2648,Z2648⟩,⟨Z3297,(R Z7794 u119 119),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1151,(R (R Z4814 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u121 Z2093 121),Z5854,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2860,(R (R Z7205 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z558 91),Z3876,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1364 27),(R Z4955 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2341,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2974 121),(R Z7477 u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z755,(R Z4348 u22 22),Z755,Z755⟩,⟨Z1533,Z5338,Z1533,Z1533⟩,⟨Z2465,Z6664,Z2465,Z2465⟩,⟨Z3203,(R (R Z7688 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨Z1650,Z5536,Z1650,Z1650⟩,⟨Z2665,Z7022,Z2665,Z2665⟩,⟨Z3313,(R Z7846 u119 119),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R (R Z4742 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5591,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u37 Z2703 37),Z7094,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3745,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1223 u22 22),(R (R Z4846 u8 8) u72 72),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2214,(R Z6094 u119 119),Z2214,Z2214⟩,⟨Z2896,Z7257,Z2896,Z2896⟩⟩,⟨⟨Z671,(R (R Z4020 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1396 27),(R Z5058 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R (R Z6495 u34 34) u98 98),Z2381,Z2381⟩,⟨Z3089,Z7556,Z3089,Z3089⟩⟩,⟨⟨(R Z798 u8 8),Z4436,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2542,Z6908,Z2542,Z2542⟩,⟨Z3265,(R (R Z7742 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1029 68),(R (R Z4767 u8 8) u72 72),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1899 101),Z5748,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2781,(R (R Z7128 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,⟨(R Z1250 u72 72),(R (R Z4880 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6182 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2923 57),(R (R Z7424 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u77 Z701 77),Z4108,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),(R (R Z6548 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3138 121),(R Z7599 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4528,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),(R Z5432 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z6956,Z2594,Z2594⟩,⟨Z3281,(R (R (R Z7764 u34 34) u98 98) u119 119),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z5819,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2808,Z7159,Z2808,Z2808⟩⟩,⟨⟨Z509,Z3833,Z509,Z509⟩,⟨Z1344,(R (R Z4898 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 Z2304 101),(R (R Z6362 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2944 121),(R (R Z7452 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z717,Z4296,Z717,Z717⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨(R u44 Z2446 44),Z6582,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3188,(R (R Z7648 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R Z906 u22 22),Z4620,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1634,(R Z5494 u22 22),Z1634,Z1634⟩,⟨Z2652,(R (R Z6992 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3301,Z7807,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3615,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1162,(R (R Z4819 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u121 Z2106 121),Z5865,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2864,(R Z7218 u85 85),Z2864,Z2864⟩⟩,⟨⟨Z592,Z3882,Z592,Z592⟩,⟨(R u91 Z1379 91),(R Z4964 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R Z6434 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2978 121),(R Z7486 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,(R Z4356 u22 22),Z760,Z760⟩,⟨Z1538,Z5345,Z1538,Z1538⟩,⟨Z2475,(R Z6682 u119 119),Z2475,Z2475⟩,⟨Z3207,(R (R Z7693 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z932,Z4684,Z932,Z932⟩,⟨Z1654,Z5541,Z1654,Z1654⟩,⟨Z2675,Z7030,Z2675,Z2675⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1011,(R (R Z4752 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5637,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2720 37),(R Z7099 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3750,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1228,(R (R Z4855 u8 8) u72 72),Z1228,Z1228⟩,⟨(R Z2221 u108 108),Z6114,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2900,Z7268,Z2900,Z2900⟩⟩,⟨⟨Z685,(R (R Z4032 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1401 27),Z5085,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6526 u119 119),Z2389,Z2389⟩,⟨Z3100,(R (R (R Z7578 u34 34) u85 85) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z803 u8 8),Z4452,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),Z5405,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u34 34),Z6935,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3269,(R (R (R Z7746 u34 34) u98 98) u119 119),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u68 Z1035 68),(R (R Z4780 u8 8) u72 72),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1934 101),Z5789,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2790,(R (R Z7133 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z485,Z3811,Z485,Z485⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4884 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6210,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2932 121),Z7431,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z705 77),Z4148,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1470 u13 13),Z5139,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2434 u103 103),(R (R Z6553 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3149 121),(R Z7608 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4544,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1614,(R Z5456 u22 22),Z1614,Z1614⟩,⟨Z2623,(R Z6963 u85 85),Z2623,Z2623⟩,⟨Z3285,(R (R (R Z7768 u34 34) u98 98) u119 119),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3570,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1142 u85 85),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5834,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2815,(R Z7165 u119 119),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z541 91),Z3860,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,(R (R Z4902 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2313 101),Z6370,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2948 57),Z7458,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z731,Z4307,Z731,Z731⟩,⟨Z1519,(R Z5315 u22 22),Z1519,Z1519⟩,⟨Z2450,(R Z6594 u119 119),Z2450,Z2450⟩,⟨Z3195,Z7661,Z3195,Z3195⟩⟩,⟨⟨Z913,Z4636,Z913,Z913⟩,⟨Z1641,(R Z5504 u22 22),Z1641,Z1641⟩,⟨(R u36 Z2657 36),(R (R Z6997 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3305,(R Z7817 u119 119),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3661,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4823 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨Z2868,(R (R Z7238 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z603,Z3890,Z603,Z603⟩,⟨(R u91 Z1383 91),Z5022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),(R (R Z6454 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u77 Z765 77),Z4380,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1542,Z5352,Z1542,Z1542⟩,⟨(R Z2482 u108 108),(R Z6702 u119 119),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩,⟨⟨Z936,Z4700,Z936,Z936⟩,⟨Z1658,Z5556,Z1658,Z1658⟩,⟨Z2682,(R (R Z7043 u34 34) u98 98),Z2682,Z2682⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5572,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u100 100),(R Z7080 u119 119),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4831 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6058,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2873,(R (R Z7249 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z3988 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1389 91),Z5032,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6470,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7527 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4408,Z777,Z777⟩,⟨Z1547,Z5361,Z1547,Z1547⟩,⟨(R Z2487 u108 108),Z6892,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3247,(R (R Z7733 u34 34) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R (R Z4759 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1883 37),Z5718,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2764,Z7109,Z2764,Z2764⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3757,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1236,(R (R Z4869 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2227 44),(R (R Z6131 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2905,(R Z7285 u119 119),Z2905,Z2905⟩⟩,⟨⟨Z690,(R (R Z4044 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1423 91),(R Z5091 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R (R Z6537 u34 34) u98 98),Z2404,Z2404⟩,⟨(R u57 Z3106 57),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨(R u91 Z1584 91),Z5416,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6941,Z2585,Z2585⟩,⟨Z3274,(R (R (R Z7757 u34 34) u98 98) u119 119),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1068,(R (R Z4788 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u37 Z1959 37),Z5799,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2798,Z7140,Z2798,Z2798⟩⟩,⟨⟨Z498,Z3818,Z498,Z498⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4889 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6310 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2937 121),(R (R Z7444 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,Z4264,Z710,Z710⟩,⟨(R Z1495 u85 85),Z5175,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,(R (R Z6560 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3173,(R (R Z7625 u85 85) u119 119),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z859 65),Z4596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,(R Z5463 u22 22),Z1622,Z1622⟩,⟨(R Z2645 u119 119),(R (R Z6972 u34 34) u98 98),(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3294,Z7786,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3591,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1147,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1147,Z1147⟩,⟨(R (R Z2061 u72 72) u103 103),Z5850,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2830,Z7193,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z554 91),Z3873,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1356,(R Z4922 u22 22),Z1356,Z1356⟩,⟨Z2329,Z6398,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z7467,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z752 77),(R Z4324 u22 22),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1529,Z5328,Z1529,Z1529⟩,⟨Z2455,(R Z6624 u119 119),Z2455,Z2455⟩,⟨Z3200,(R Z7676 u119 119),Z3200,Z3200⟩⟩,⟨⟨Z922,Z4659,Z922,Z922⟩,⟨Z1647,Z5515,Z1647,Z1647⟩,⟨Z2662,Z7006,Z2662,Z2662⟩,⟨Z3310,(R Z7840 u119 119),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z5580,Z1811,Z1811⟩,⟨(R Z2698 u100 100),Z7087,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z324 u8 8),Z3727,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1210,(R (R Z4840 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 Z2175 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2877,(R (R Z7254 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4004 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1393 91),Z5043,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,(R Z6488 u119 119),Z2378,Z2378⟩,⟨Z3052,Z7533,Z3052,Z3052⟩⟩,⟨⟨Z790,Z4424,Z790,Z790⟩,⟨Z1551,Z5371,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z6902,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3262 u119 119),(R (R Z7738 u34 34) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z1026,(R (R Z4764 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z5736,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7119,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z475,Z3780,Z475,Z475⟩,⟨Z1245,(R (R Z4875 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6158,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R Z2910 u119 119),(R Z7411 u85 85),(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R u77 Z698 77),Z4088,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1427 91),Z5106,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R (R Z6545 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u121 Z3132 121),(R (R (R (R Z7595 u34 34) u85 85) u98 98) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z819,Z4512,Z819,Z819⟩,⟨(R u91 Z1591 91),(R Z5425 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z6951,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3278,(R (R (R Z7761 u34 34) u98 98) u119 119),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z4795 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1969 37),Z5804,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,Z7146,Z2803,Z2803⟩⟩,⟨⟨Z506,Z3824,Z506,Z506⟩,⟨Z1329,(R (R Z4894 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u37 Z2284 37),Z6338,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z714,Z4284,Z714,Z714⟩,⟨Z1504,Z5201,Z1504,Z1504⟩,⟨Z2443,(R (R Z6566 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3181,(R (R Z7644 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z898,Z4608,Z898,Z898⟩,⟨Z1628,(R Z5484 u22 22),Z1628,Z1628⟩,⟨Z2649,Z6983,Z2649,Z2649⟩,⟨Z3298,Z7803,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3604,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1152,(R (R Z4815 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u121 Z2096 121),Z5857,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,Z7207,Z2861,Z2861⟩⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,⟨(R u27 Z1371 27),(R Z4957 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2342,(R Z6418 u85 85),Z2342,Z2342⟩,⟨(R u121 Z2975 121),Z7478,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z757,(R Z4352 u22 22),Z757,Z757⟩,⟨Z1534,Z5339,Z1534,Z1534⟩,⟨Z2469,(R Z6666 u119 119),Z2469,Z2469⟩,⟨Z3204,(R (R Z7689 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z929,Z4672,Z929,Z929⟩,⟨Z1651,Z5537,Z1651,Z1651⟩,⟨(R u36 Z2666 36),Z7024,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3314,(R Z7848 u119 119),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R Z4743 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1815 u100 100),Z5601,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2708 37),(R Z7096 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3746,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4847 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2217 u108 108),Z6098,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2897,(R Z7263 u119 119),Z2897,Z2897⟩⟩,⟨⟨Z682,(R (R Z4023 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1398 27),Z5075,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z6496 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3093,(R Z7559 u119 119),Z3093,Z3093⟩⟩,⟨⟨(R Z799 u8 8),Z4440,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z6909,Z2554,Z2554⟩,⟨Z3266,(R (R Z7743 u34 34) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3510,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1031 68),(R (R Z4773 u8 8) u72 72),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1901 101),Z5749,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2783,(R (R Z7129 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨Z482,Z3787,Z482,Z482⟩,⟨(R Z1252 u72 72),(R (R Z4881 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2235 44),Z6186,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2929 57),Z7425,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 Z702 77),Z4112,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1446,Z5119,Z1446,Z1446⟩,⟨(R Z2430 u103 103),(R (R Z6549 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3142 121),(R Z7600 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z826,Z4532,Z826,Z826⟩,⟨(R u91 Z1598 91),(R Z5441 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6958,Z2600,Z2600⟩,⟨Z3282,(R (R Z7765 u34 34) u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z5820,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2810,Z7160,Z2810,Z2810⟩⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,⟨Z1345,(R (R Z4899 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u101 Z2307 101),(R (R Z6363 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2945 121),Z7453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z723,Z4300,Z723,Z723⟩,⟨Z1512,Z5303,Z1512,Z1512⟩,⟨(R u44 Z2447 44),Z6586,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3192,(R (R Z7649 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z908 u22 22),Z4624,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1635,(R Z5496 u22 22),Z1635,Z1635⟩,⟨Z2654,(R (R Z6993 u34 34) u98 98),Z2654,Z2654⟩,⟨Z3302,Z7808,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3616,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1164,(R (R Z4820 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2112,Z5869,Z2112,Z2112⟩,⟨Z2865,(R Z7223 u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z593 68),Z3883,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1380 91),(R Z4965 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R Z6438 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2979 121),(R (R (R Z7491 u34 34) u85 85) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 Z761 77),(R Z4360 u22 22),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1539,Z5349,Z1539,Z1539⟩,⟨Z2476,Z6690,Z2476,Z2476⟩,⟨Z3208,(R (R Z7694 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z933,Z4688,Z933,Z933⟩,⟨Z1655,Z5552,Z1655,Z1655⟩,⟨Z2677,(R Z7034 u119 119),Z2677,Z2677⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1012 u4 4),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5649,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u101 Z2732 101),(R Z7101 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,Z3752,Z406,Z406⟩,⟨Z1229,(R (R Z4856 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2222,(R Z6118 u85 85),Z2222,Z2222⟩,⟨Z2901,(R Z7270 u119 119),Z2901,Z2901⟩⟩,⟨⟨Z686,(R (R Z4033 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1403 27),Z5086,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z6533 u34 34) u98 98),Z2392,Z2392⟩,⟨(R Z3101 u108 108),(R Z7579 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z804,Z4456,Z804,Z804⟩,⟨(R u27 Z1566 27),Z5409,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,(R (R Z6936 u34 34) u98 98),Z2568,Z2568⟩,⟨Z3270,(R (R Z7747 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,(R (R Z4781 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1935 101),Z5790,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2792,(R (R Z7134 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨Z486,Z3813,Z486,Z486⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4885 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),(R Z6226 u119 119),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),(R (R Z7434 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z706 77),Z4155,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R Z1472 u13 13),Z5158,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2435,(R (R Z6554 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3155,(R (R Z7610 u85 85) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z830,Z4548,Z830,Z830⟩,⟨Z1615,(R Z5458 u22 22),Z1615,Z1615⟩,⟨Z2630,(R Z6966 u85 85),Z2630,Z2630⟩,⟨Z3289,Z7773,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3572,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1143 u85 85),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2051,Z5843,Z2051,Z2051⟩,⟨Z2821,Z7169,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1352,(R (R Z4903 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u101 Z2316 101),Z6378,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2949 57),(R Z7459 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z732,Z4308,Z732,Z732⟩,⟨(R Z1524 u22 22),(R Z5316 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2451,(R Z6596 u119 119),Z2451,Z2451⟩,⟨Z3196,Z7662,Z3196,Z3196⟩⟩,⟨⟨Z914,Z4640,Z914,Z914⟩,⟨Z1642,(R Z5505 u22 22),Z1642,Z1642⟩,⟨Z2658,(R (R Z6998 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3306,(R Z7835 u119 119),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3663,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4824 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2162,Z6034,Z2162,Z2162⟩,⟨Z2869,Z7239,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z605 68),Z3891,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1384 91),Z5023,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2358,(R (R Z6456 u34 34) u98 98),Z2358,Z2358⟩,⟨Z2998,(R (R Z7522 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u77 Z766 77),Z4387,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1543,Z5354,Z1543,Z1543⟩,⟨(R Z2483 u108 108),Z6706,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3219,Z7700,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z941 27),Z4704,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,Z5568,Z1659,Z1659⟩,⟨Z2684,Z7044,Z2684,Z2684⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨Z2695,(R Z7082 u85 85),Z2695,Z2695⟩⟩,⟨⟨(R Z321 u8 8),Z3690,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R Z4834 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2168 u98 98),(R (R Z6061 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2874,(R (R Z7251 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u77 Z657 77),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1390 91),Z5033,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6474,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7528 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z780,Z4412,Z780,Z780⟩,⟨Z1548,Z5362,Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z6893,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3258 u119 119),(R (R Z7735 u34 34) u98 98),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3473,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1018 68),(R (R Z4760 u8 8) u72 72),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1885 37),Z5730,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u38 38),Z7110,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3763,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1238,(R (R Z4870 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6132 u34 34) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R Z2907 u119 119),(R Z7290 u119 119),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z691,(R (R Z4048 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1424 91),(R Z5094 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R (R Z6538 u34 34) u98 98),Z2406,Z2406⟩,⟨(R u57 Z3112 57),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z813,Z4488,Z813,Z813⟩,⟨(R u91 Z1585 91),Z5417,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),(R Z6944 u119 119),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3275,(R (R Z7758 u34 34) u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R (R Z4790 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1960 37),Z5800,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,Z7142,Z2800,Z2800⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4890 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2246 44),(R (R Z6312 u34 34) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2938 121),(R (R Z7445 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z711,Z4268,Z711,Z711⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨(R u44 Z2440 44),(R (R (R Z6562 u34 34) u98 98) u119 119),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3174,(R (R Z7632 u85 85) u119 119),Z3174,Z3174⟩⟩,⟨⟨(R u65 Z866 65),Z4600,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,(R Z5474 u22 22),Z1623,Z1623⟩,⟨(R Z2646 u119 119),Z6974,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3295,Z7788,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3593,(R (R (R u68 Z192 68) u72 72) u100 100),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z1148,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1148,Z1148⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z5851,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2831,Z7194,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z555 91),Z3874,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1357,Z4939,Z1357,Z1357⟩,⟨Z2333,(R Z6402 u85 85),Z2333,Z2333⟩,⟨(R u57 Z2955 57),Z7474,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z753 77),(R Z4328 u22 22),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1530,Z5329,Z1530,Z1530⟩,⟨Z2463,Z6626,Z2463,Z2463⟩,⟨Z3201,(R Z7680 u119 119),Z3201,Z3201⟩⟩,⟨⟨Z924,Z4660,Z924,Z924⟩,⟨Z1648,Z5517,Z1648,Z1648⟩,⟨(R u36 Z2663 36),Z7008,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3311,Z7841,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R (R Z4737 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5581,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2699 u100 100),Z7089,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z326,Z3742,Z326,Z326⟩,⟨Z1219,(R (R Z4842 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2185,Z6078,Z2185,Z2185⟩,⟨Z2878,(R (R (R Z7255 u34 34) u98 98) u119 119),Z2878,Z2878⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4008 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨Z2379,(R (R Z6493 u34 34) u98 98),Z2379,Z2379⟩,⟨(R u44 Z3069 44),Z7552,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z793,Z4428,Z793,Z793⟩,⟨Z1552,Z5372,Z1552,Z1552⟩,⟨Z2537,Z6906,Z2537,Z2537⟩,⟨(R Z3263 u119 119),(R (R (R Z7739 u34 34) u98 98) u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1027 68),(R (R Z4765 u8 8) u72 72),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1892 101),Z5737,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7122,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,⟨(R Z1248 u72 72),(R (R Z4876 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6162 u119 119),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2911,(R (R (R Z7413 u34 34) u85 85) u98 98),Z2911,Z2911⟩⟩,⟨⟨(R u77 Z699 77),Z4092,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1428 91),Z5108,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z6546 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u121 Z3136 121),(R (R (R Z7596 u34 34) u85 85) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z822,Z4520,Z822,Z822⟩,⟨(R u91 Z1592 91),(R Z5427 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z6953,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3279,(R (R Z7762 u34 34) u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3551,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1136,(R (R Z4796 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z5811,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,(R Z7150 u119 119),Z2804,Z2804⟩⟩,⟨⟨Z507,Z3825,Z507,Z507⟩,⟨Z1330,(R (R Z4895 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u37 Z2287 37),Z6354,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z715,Z4288,Z715,Z715⟩,⟨Z1506,Z5206,Z1506,Z1506⟩,⟨Z2444,(R (R Z6568 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3186,(R (R Z7646 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z899,Z4612,Z899,Z899⟩,⟨Z1629,(R Z5490 u22 22),Z1629,Z1629⟩,⟨(R u36 Z2650 36),Z6986,(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3299,Z7805,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3613,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1158,(R (R Z4817 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z5858,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2862,(R Z7215 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨(R u27 Z1377 27),(R Z4959 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R Z6426 u85 85),Z2345,Z2345⟩,⟨(R u121 Z2976 121),(R Z7481 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,(R Z4353 u22 22),Z758,Z758⟩,⟨Z1535,Z5340,Z1535,Z1535⟩,⟨Z2470,Z6670,Z2470,Z2470⟩,⟨Z3205,(R (R Z7691 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z930,Z4676,Z930,Z930⟩,⟨Z1652,Z5538,Z1652,Z1652⟩,⟨(R u36 Z2667 36),(R Z7025 u119 119),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3315,(R Z7852 u119 119),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R (R Z4744 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5618,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u37 Z2710 37),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3747,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4850 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2219 u108 108),Z6102,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2898,Z7266,Z2898,Z2898⟩⟩,⟨⟨Z683,(R (R Z4024 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1399 27),Z5076,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2386,Z6510,Z2386,Z2386⟩,⟨Z3096,(R (R (R Z7568 u34 34) u85 85) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R Z801 u8 8),Z4444,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z5403,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u34 34),Z6911,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3267,(R (R Z7744 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3512,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1032 68),(R (R Z4776 u8 8) u72 72),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5750,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2786,(R (R Z7131 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z483,Z3789,Z483,Z483⟩,⟨(R Z1253 u72 72),(R (R Z4882 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2236 44),(R (R Z6194 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2930 121),Z7426,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z703 77),Z4116,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1447,Z5120,Z1447,Z1447⟩,⟨(R Z2432 u103 103),(R (R Z6550 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3143 121),(R (R Z7603 u85 85) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4536,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1603,(R Z5443 u22 22),Z1603,Z1603⟩,⟨Z2616,(R Z6959 u85 85),Z2616,Z2616⟩,⟨Z3283,(R (R (R Z7766 u34 34) u98 98) u119 119),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z5822,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,(R Z7161 u119 119),Z2811,Z2811⟩⟩,⟨⟨Z511,Z3858,Z511,Z511⟩,⟨Z1347,(R (R Z4900 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u101 Z2310 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4304,Z724,Z724⟩,⟨Z1513,(R Z5313 u22 22),Z1513,Z1513⟩,⟨(R u44 Z2448 44),Z6588,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3193,(R (R (R Z7650 u34 34) u98 98) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z910,Z4628,Z910,Z910⟩,⟨Z1636,(R Z5498 u22 22),Z1636,Z1636⟩,⟨(R u36 Z2655 36),(R (R Z6995 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3303,(R Z7810 u119 119),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3619,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1180,(R (R Z4821 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2117,Z5870,Z2117,Z2117⟩,⟨Z2866,(R (R Z7228 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z596 68),Z3886,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1381 91),Z4975,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),(R (R Z6442 u85 85) u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2980 121),(R Z7495 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u77 Z763 77),(R Z4364 u22 22),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1540,Z5350,Z1540,Z1540⟩,⟨Z2477,(R Z6696 u119 119),Z2477,Z2477⟩,⟨Z3209,(R (R (R Z7695 u34 34) u98 98) u119 119),Z3209,Z3209⟩⟩,⟨⟨Z934,Z4692,Z934,Z934⟩,⟨Z1656,Z5553,Z1656,Z1656⟩,⟨Z2678,Z7035,Z2678,Z2678⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1013 u4 4),(R (R Z4754 u8 8) u72 72),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1879 37),Z5656,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R Z7102 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1231,(R (R Z4857 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 Z2224 44),Z6122,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2902,Z7278,Z2902,Z2902⟩⟩,⟨⟨Z687,(R (R Z4035 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1404 27),(R Z5088 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R (R Z6534 u34 34) u98 98),Z2398,Z2398⟩,⟨(R Z3102 u108 108),(R (R Z7586 u85 85) u119 119),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z806,Z4460,Z806,Z806⟩,⟨(R u27 Z1571 27),Z5412,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6937,Z2574,Z2574⟩,⟨Z3271,(R (R Z7754 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1065 u22 22),(R (R Z4783 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1939 101),Z5793,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2793,(R (R (R Z7135 u34 34) u98 98) u119 119),Z2793,Z2793⟩⟩,⟨⟨Z488,Z3814,Z488,Z488⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4886 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6294,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2934 121),Z7435,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 Z707 77),Z4163,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u77 Z1476 77),Z5161,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u44 Z2436 44),(R (R Z6555 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,(R Z7618 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z836 1),Z4552,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1618,(R Z5460 u22 22),Z1618,Z1618⟩,⟨(R Z2641 u119 119),(R Z6968 u85 85),(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3291,(R Z7774 u119 119),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3575,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R Z1144 u85 85),(R (R (R Z4808 u8 8) u22 22) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2058 u100 100) u103 103),Z5847,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2824,(R Z7170 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1353,Z4912,Z1353,Z1353⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6382,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u57 Z2950 57),Z7462,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z4312,Z733,Z733⟩,⟨(R Z1526 u22 22),(R Z5321 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2452 44),Z6610,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3197,(R Z7665 u119 119),Z3197,Z3197⟩⟩,⟨⟨Z918,Z4644,Z918,Z918⟩,⟨Z1643,(R Z5506 u22 22),Z1643,Z1643⟩,⟨(R u36 Z2659 36),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3307,Z7836,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3666,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4825 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6042,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2870,Z7242,Z2870,Z2870⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z3976 u8 8) u72 72),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1385 91),Z5025,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6458,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7523 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4388,Z768,Z768⟩,⟨Z1544,Z5355,Z1544,Z1544⟩,⟨(R Z2484 u108 108),(R Z6710 u119 119),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3233,Z7702,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z945 27),Z4712,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5569,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2686,(R Z7051 u119 119),Z2686,Z2686⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37314 ok37314)
