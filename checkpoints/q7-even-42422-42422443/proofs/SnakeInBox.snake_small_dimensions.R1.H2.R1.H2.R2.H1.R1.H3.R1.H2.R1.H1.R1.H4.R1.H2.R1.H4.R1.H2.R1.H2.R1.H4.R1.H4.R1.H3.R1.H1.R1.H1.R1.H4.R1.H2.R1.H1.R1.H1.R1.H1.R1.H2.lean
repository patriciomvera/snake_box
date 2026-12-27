import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770504547611443392) (lf 8781641078763290329156) (lf 57349)) (node (lf 2751782921) (lf 1008913531397734458) (lf 2751782921) (lf 2751782921)) (node (lf 811075) (lf 7084387492795500675124) (lf 811075) (lf 811075)) (node (lf 64328745918533) (lf 7231817309306648477710) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1206988890263601156) (lf 3522871) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369121227842879528) (lf 138554572243011) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906480325) (lf 8412724220483030745172) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 1310752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805780617) (lf 3285391) (lf 10805780617) (lf 10805780617)) (node (lf 9150449853405299277976) (lf 1080958479038251036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101255893) (lf 103363220307976) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 130852219371546) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282383) (lf 878296495940796446) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 1080987066475216926) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976811344028) (lf 8191048000041778364428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527037) (lf 9445732852826087604256) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8707863122861712195676) (lf 1335443)) (node (lf 128654538801314) (lf 1144021520621748288) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670170696942895236) (lf 9298167918430513791028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 107761669537806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 927837191354310790) (lf 3195205) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607917) (lf 9297861658262689251352) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731087) (lf 1117024664285020260) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 1949806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 1080969474154692636) (lf 1548349) (lf 1548349)) (node (lf 15101141145) (lf 8781496930589865377800) (lf 15101141145) (lf 15101141145)) (node (lf 1693423836756607032) (lf 8781532969282489057306) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 53328528793625) (lf 878304193193394216) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 8412553059507934543912) (lf 12819226783) (lf 12819226783)) (node (lf 123710025162911) (lf 120955675049996) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 122058944790596) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 963886881576763476) (lf 15906218125) (lf 15906218125)) (node (lf 4899528773) (lf 9150620990736868098106) (lf 4899528773) (lf 4899528773)) (node (lf 1621361843396968520) (lf 8191201123528620867598) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (node (lf 516153) (lf 8264979098121896673304) (lf 516153) (lf 516153)) (node (lf 5839151123) (lf 8781280757807751200776) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 140750105870396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397517) (lf 878287699444989976) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311901) (lf 9150620974244193681436) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255135771) (lf 9445732839631948070920) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 120957017227296) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329823) (lf 878307491996762156) (lf 12953329823) (lf 12953329823)) (node (lf 96716463925156082222497824) (lf 9150611973642008690728) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8657838175) (lf 8117450174931155845132) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808577) (lf 130857722298476) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205143286557491204) (lf 3440943) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702671) (lf 131956428505099) (lf 11879702671) (lf 11879702671)) (node (lf 876623) (lf 8412679177889687191624) (lf 876623) (lf 876623)) (node (lf 1958123) (lf 8707863079980758712334) (lf 1958123) (lf 1958123))) (node (node (lf 14429708439) (lf 3342687) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 6862900449926877265948) (lf 4362543145) (lf 4362543145)) (node (lf 14832804037) (lf 108860778528776) (lf 14832804037) (lf 14832804037)) (node (lf 1666398940121808978) (lf 129757271130206) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1302559) (lf 878296495806578716) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 9297969747952281223198) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725987057693) (lf 96766418878476) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 8117450185926272122912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 1116999921649516590) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 9371810775139363586092) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474209) (lf 8781713105571002810380) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358904001) (lf 7305793462074738245692) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 9445732872617296904260) (lf 90119)) (node (lf 97318121824393) (lf 1135014320964337722) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 8264979113515059462196) (lf 1859779) (lf 1859779)) (node (lf 134156258156770) (lf 87970459942926) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 11611119757) (lf 3473723) (lf 11611119757) (lf 11611119757)) (node (lf 106114751783085) (lf 1135043458626453624) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480269) (lf 1080987070233313366) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 108862389141536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091610) (lf 7895990175650529263644) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15101255881) (lf 122054918258696) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 900827138461597726) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 7379472340983537303592) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 87970325725196) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 108863462883376) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3162383) (lf 8781713150650979549278) (lf 1089541)) (node (lf 1417261) (lf 1008916274136809539) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848834) (lf 8265006138411358617658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130857387475110) (lf 129751902421006) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10805698697) (lf 3162439) (lf 10805698697) (lf 10805698697)) (node (lf 16174686377) (lf 8264852997332330070040) (lf 16174686377) (lf 16174686377)) (node (lf 16040845519) (lf 1144050660901109880) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 108863462883376) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888236557) (lf 3539325) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 1080980469271134236) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008923978503880856) (lf 9445615746041636225032) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140754200461496) (lf 8707755000186771390490) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 53330676293661) (lf 963877533915988008) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 140202699579551) (lf 140746884644876) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 120959567364166) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884109) (lf 131955624009812) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899528713) (lf 8412616123096857378880) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 8191237152325639897102) (lf 1925227) (lf 1925227))) (node (node (lf 115459056910483) (lf 3424599) (lf 115459056910483) (lf 115459056910483)) (node (lf 1564857) (lf 8265006119719660945432) (lf 1564857) (lf 1564857)) (node (lf 14698602707) (lf 6493893499862860808200) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572230797) (lf 878307490654584856) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 1144046257217454108) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853147) (lf 6493893502061884063756) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 140748226822176) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 1008913530458210348) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 1135039058768003112) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6510321697) (lf 9445615748240659480588) (lf 6510321697) (lf 6510321697)) (node (lf 70926889394241) (lf 8191237171017337569328) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10268778631) (lf 3211569) (lf 10268778631) (lf 10268778631)) (node (lf 11745419407) (lf 1135030264486920288) (lf 11745419407) (lf 11745419407)) (node (lf 1695949) (lf 9371954905720602493000) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 9445804900524521013262) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639529) (lf 1080950782456741916) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269653364932) (lf 130851011411976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 6936696432321592819738) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 900827138327379996) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472861) (lf 8486340030305348829214) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492374438441861148) (lf 120955675049996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768221) (lf 9445615759235775758368) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 1080989266438029356) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 1163278) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751809) (lf 8781532987974186729532) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8781641079862801956934) (lf 77978150488493595035746308)) (node (lf 96768366002312) (lf 954870336271843392) (lf 96768366002312) (lf 96768366002312)) (node (lf 11953868501719538221060) (lf 9150422829054728552500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134156258156740) (lf 7305631307199385174030) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 9961593097067773902854) (lf 3350935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702697) (lf 6198808653873847435288) (lf 11879702697) (lf 11879702697)) (node (lf 778319) (lf 9298185957018279116896) (lf 778319) (lf 778319)) (node (lf 9298240007368016167084) (lf 130852622024736) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85232590831888008332066826) (lf 3375481) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107355) (lf 1080962877084827676) (lf 12685107355) (lf 12685107355)) (node (lf 16711868569) (lf 7231916385199915925512) (lf 16711868569) (lf 16711868569)) (node (lf 16980549845) (lf 7305757414586021543962) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 1026927928028200990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701855) (lf 8117288045344570212364) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872510601273245884) (lf 130853695766576) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 131954817695811) (lf 59927477723149) (lf 59927477723149)) (node (lf 127008023109831) (lf 1080973874214535226) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040425) (lf 7305703364793423233038) (lf 6913040425) (lf 6913040425))) (node (node (lf 11879424137) (lf 3178833) (lf 11879424137) (lf 11879424137)) (node (lf 1387172460931514421) (lf 7379454317788934766616) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6510207049) (lf 5682227753418909384712) (lf 6510207049) (lf 6510207049)) (node (lf 140203907735759) (lf 130853695766576) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51129237069837) (lf 3441023) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 9150593952646429409308) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867118911640) (lf 8781541966586139164680) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 9445723842328297963546) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 131952669949963) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010417) (lf 1080973873006575656) (lf 35738222010417) (lf 35738222010417)) (node (lf 9371954918371161194654) (lf 8191147079233580695564) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153061709118423230) (lf 140750776959046) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 598025) (lf 8412724209487914467392) (lf 598025) (lf 598025)) (node (lf 8255299691) (lf 8191246159524894654478) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3195229) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 51132995625029) (lf 8190993954647226564616) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541484) (lf 122059079008326) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 121508719763613) (lf 1008913529116033048) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 6862945487022662680606) (lf 106115557187757) (lf 106115557187757)) (node (lf 14698569883) (lf 8117206980551277395980) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 8707655924293503942688) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 1116999921515298860) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744829) (lf 1080962878158569516) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101321437) (lf 8781541968785162420236) (lf 15101321437) (lf 15101321437)) (node (lf 14167680481138641207360) (lf 8707755012281399296048) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 13490135177) (lf 3391797) (lf 13490135177) (lf 13490135177)) (node (lf 16040452239) (lf 1117018065000661092) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 9371972920119112007752) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 103364428267546) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1261038684137005078) (lf 3539307) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416622745) (lf 7379454319987958022172) (lf 12416622745) (lf 12416622745)) (node (lf 1540278906820018198) (lf 7305604282303086018568) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2007157) (lf 8707583863400931000346) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 1026927927893983260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905906333) (lf 7379562407478526738462) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053766869) (lf 140746884644876) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 8781541979780278698016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11342766215) (lf 1026927929504596020) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 8264979110216524578862) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 108861181181966) (lf 15772475619) (lf 15772475619)) (node (lf 141303956250849) (lf 8707854098070271393852) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 9445732873716808532038) (lf 1597573)) (node (lf 12550791341) (lf 1035935129564659776) (lf 12550791341) (lf 12550791341)) (node (lf 125908377215173) (lf 9298023803242437673012) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 8781370833098833657870) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 3473729) (lf 10671480967) (lf 10671480967)) (node (lf 16174686383) (lf 7084252369413516525592) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 1144046261780856928) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007367613317292) (lf 1622086) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 1080966175619760156) (lf 16845889723) (lf 16845889723)) (node (lf 16711852233) (lf 8781442887394336833544) (lf 16711852233) (lf 16711852233)) (node (lf 16443416757) (lf 7305793443383040573466) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 1116999920575774750) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 7379508369780556333096) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 96766418878476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14093889002893577404478) (lf 129754989428796) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1105927) (lf 3408153) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 1135017070347386952) (lf 11879686285) (lf 11879686285)) (node (lf 8486466154191170060422) (lf 8486511182484352008250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121000009) (lf 8781442890692871716878) (lf 8121000009) (lf 8121000009))) (node (node (lf 96766553849992) (lf 3293521) (lf 96766553849992) (lf 96766553849992)) (node (lf 134153036562613) (lf 9150395792063801491480) (lf 134153036562613) (lf 134153036562613)) (node (lf 22549364814) (lf 6936606350433440595976) (lf 22549364814) (lf 22549364814)) (node (lf 131407411994799) (lf 120958896275516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384602653) (lf 3277185) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 1080989265364287516) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376087635) (lf 8781641045777941495816) (lf 6376087635) (lf 6376087635)) (node (lf 17114833147) (lf 96767761055776) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954589) (lf 1135014319756378152) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 1080987067146305576) (lf 70922862567457) (lf 70922862567457)) (node (lf 1843297) (lf 7305757406889440149516) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 140752253354076) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355901063) (lf 3440941) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 1135024766928781398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490495625) (lf 1117024661869101120) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 8191345238716696985614) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3162463) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 9298167903037351002136) (lf 4362543157) (lf 4362543157)) (node (lf 1531287650685304900) (lf 1114120) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753663525040) (lf 122060555403356) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 990895282853224602) (lf 1135014318682636312) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103916399599773) (lf 7895990176750040891422) (lf 103916399599773) (lf 103916399599773)) (node (lf 51133398294557) (lf 9445372553860781031436) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 8117414157129253093408) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15101075617) (lf 900827139535339566) (lf 15101075617) (lf 15101075617)) (node (lf 106115557171377) (lf 9297996777246626889772) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321377) (lf 8781641047976964751372) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002305) (lf 8707863098672456384560) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 122891) (lf 3359031) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 1117019164512288870) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925315) (lf 1117024662405972040) (lf 1925315) (lf 1925315)) (node (lf 132507057873125) (lf 122056126218266) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 88520954929289) (lf 3260781) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 9150341751067296202780) (lf 16711688377) (lf 16711688377)) (node (lf 14967038103) (lf 8707583853505326350344) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 108861986488346) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282395) (lf 1116999920441557020) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401632412) (lf 1080973872335487006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103322218653) (lf 6936669403027247153164) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 8781641058972081029152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503581351) (lf 1144021519816441908) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 1080973873409228846) (lf 1597507) (lf 1597507)) (node (lf 6778806341) (lf 130851414065166) (lf 6778806341) (lf 6778806341)) (node (lf 9482770506747171700960) (lf 8707755023276515573828) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 9445723865418042146884) (lf 90117)) (node (lf 31339370061833) (lf 1035935129162006586) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 7379535397975390371892) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 7305604285601620901902) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1206988891270258698) (lf 3359035) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381430828) (lf 138554572824700) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758931085) (lf 1080987070099095636) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091597) (lf 96767761055776) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416458905) (lf 3309935) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9297933718055750565916) (lf 1531963) (lf 1531963)) (node (lf 14430150857) (lf 107761266884616) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 140747824168986) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326799) (lf 878300893987373086) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 1080989265498505246) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811278492) (lf 8707556834106585333772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 8781713116566119088160) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3260685) (lf 8781650099156684619868) (lf 1597587)) (node (lf 128655344124076) (lf 954873085252239432) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670172895966150788) (lf 1080989266974900276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387704518) (lf 108861181181966) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 9597722761) (lf 3227973) (lf 9597722761) (lf 9597722761)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 1135039062794535012) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538450182222) (lf 2097280) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981886983818403986) (lf 3391869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 1080973872201269276) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950489) (lf 7305793433487435923464) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 9445615755937240875034) (lf 17249018101) (lf 17249018101))) (node (node (lf 53330676293663) (lf 878307491728326696) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 8486340035802906968104) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 122055186694156) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 129755526299716) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 1008922877850550356) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 1135039059975962682) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621351947657871400) (lf 8781496933888400261134) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1234031379621265427) (lf 3539285) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 466967) (lf 8486340027006813945880) (lf 466967) (lf 466967)) (node (lf 14430150867) (lf 78074452492296) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 108864805060676) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914654638235) (lf 878288798956634136) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661785629) (lf 9298194926834138529820) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967087323) (lf 78074720927756) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 122056528871456) (lf 17114816731) (lf 17114816731))) (node (node (lf 15100813471) (lf 900827139401121836) (lf 15100813471) (lf 15100813471)) (node (lf 96718788228421268288241712) (lf 1080990365681238056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6510338081) (lf 8191237151226128269324) (lf 6510338081) (lf 6510338081)) (node (lf 70927023611969) (lf 140753327095916) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205152082650513412) (lf 3457327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040468655) (lf 131956428505155) (lf 16040468655) (lf 16040468655)) (node (lf 647179) (lf 9371909869724328706120) (lf 647179) (lf 647179)) (node (lf 1925347) (lf 8781650056275731136526) (lf 1925347) (lf 1925347))) (node (node (lf 14429642887) (lf 3375457) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 16443482325) (lf 120955406614536) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 130856782774366) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 878300893853155356) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 7379535385880762466334) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725718556701) (lf 103363488743436) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 8191237162221244547104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1859747) (lf 1135014320159031342) (lf 1859747) (lf 1859747)) (node (lf 141300197728417) (lf 1080980470344876076) (lf 141300197728417) (lf 141300197728417)) (node (lf 17248821409) (lf 9445804899425009385484) (lf 17248821409) (lf 17248821409)) (node (lf 141304358772929) (lf 8117450201319434911804) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 9445804930211334963268) (lf 155655)) (node (lf 101716705222793) (lf 1144021520219095098) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 8412553066105004310580) (lf 1613893) (lf 1613893)) (node (lf 129757741859012) (lf 6493974567954688507918) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 13758734477) (lf 3506491) (lf 13758734477) (lf 13758734477)) (node (lf 11879702701) (lf 1144050657881211000) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472097415308) (lf 1080989269256601686) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590573) (lf 120957017227296) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044376608787) (lf 3506547) (lf 17044376608787) (lf 17044376608787)) (node (lf 1414197357364863002) (lf 6862999529118679597084) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16711950551) (lf 129751499767816) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 8707655920994969059354) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 954870333990141982) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 8264916056523206393896) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034719) (lf 6936696424625011425292) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513900345000124) (lf 120958090969136) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3211535) (lf 9445804944504986124382) (lf 872488965)) (node (lf 33538393350157) (lf 1008916280780783688) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 1080969476167958586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 130851414065166) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879440521) (lf 3227975) (lf 11879440521) (lf 11879440521)) (node (lf 16174817457) (lf 8486213926217247342616) (lf 16174817457) (lf 16174817457)) (node (lf 14966972559) (lf 1144052859924365436) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735787) (lf 120958090969136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537319477275) (lf 3359103) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 8412724189696705167388) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253227672) (lf 8117459179931387346952) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 9445624763136495632410) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 1008913530189774888) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356260913) (lf 1080969474959999016) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699514015) (lf 7231916387398939181068) (lf 140202699514015) (lf 140202699514015)) (node (lf 140203773386943) (lf 122059079008326) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025420) (lf 1117009268907638868) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 598085) (lf 1080973874617188416) (lf 598085) (lf 598085)) (node (lf 7449976939) (lf 8781532962685419290638) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 1515687) (lf 8412616101106624823320) (lf 1515687) (lf 1515687)) (node (lf 14430134419) (lf 6936615357632695353352) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 130855037943876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730843) (lf 900827138058944536) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 9298275991627431346204) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14967070931) (lf 6936615359831718608908) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 131952938418187) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228420168508112928) (lf 1144046258022760488) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010313249) (lf 8117459182130410602508) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926620958785) (lf 8781532981377116962864) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11342520453) (lf 3309873) (lf 11342520453) (lf 11342520453)) (node (lf 16040452263) (lf 1144037463741677664) (lf 16040452263) (lf 16040452263)) (node (lf 1679555) (lf 8486529204579442917448) (lf 1679555) (lf 1679555)) (node (lf 59930565189677) (lf 87971265249306) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 31338296188937) (lf 3359079) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639513) (lf 6346436651858344083484) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 140746616209416) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7231844337501482516506) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 954870333855924252) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 1080966175753977886) (lf 103915996946589) (lf 103915996946589)) (node (lf 12839492372788973043740) (lf 122055186694156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768189) (lf 8117459193125526880288) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912598055) (lf 900827139937992756) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 1117024660526923820) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 96766553096206) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 8117459208518689669180) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 9445723866517553774662) (lf 1106053)) (node (lf 101166412513416) (lf 963877535526600768) (lf 101166412513416) (lf 101166412513416)) (node (lf 11953940559313576148996) (lf 9297996781644673400884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8117288046444081840142) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863866925062) (lf 3375425) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 6420169582758764707864) (lf 132503030849705) (lf 132503030849705)) (node (lf 909391) (lf 1080990369439334496) (lf 909391) (lf 909391)) (node (lf 8855504637150434525356) (lf 1441840) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85232590957989897477251082) (lf 3408249) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845873339) (lf 9297969746852769595420) (lf 16845873339) (lf 16845873339)) (node (lf 15101239497) (lf 7305703361494888349704) (lf 15101239497) (lf 15101239497)) (node (lf 16980549813) (lf 8117414153830718210074) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 1035935127282958366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 8264925063722461151272) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451359) (lf 8191075021639542636556) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089087) (lf 107764756545596) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3326223) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265865973805) (lf 131954818703432) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 8486466157489772093634) (lf 9371846811632964010042) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016393) (lf 8117360104038119899150) (lf 8121016393) (lf 8121016393))) (node (node (lf 11879587981) (lf 3211601) (lf 11879587981) (lf 11879587981)) (node (lf 1387172460931514421) (lf 1080956279746527256) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 184724396556360) (lf 5903588682303826657288) (lf 184724396556360) (lf 184724396556360)) (node (lf 140203907735727) (lf 140749300564016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51131384569883) (lf 3506559) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 9298167905236374257692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 9445624753240890982408) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 8707863086577828479002) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756967207516225560) (lf 131952670171176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222010401) (lf 9150485872852442087464) (lf 35738222010401) (lf 35738222010401)) (node (lf 9371954918371161129118) (lf 8707655913298387664908) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153061708313116862) (lf 122060555403356) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 10134610055) (lf 3293473) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 1026938375871692886) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512069) (lf 1080987068756918336) (lf 13490512069) (lf 13490512069)) (node (lf 13355992209000642732130) (lf 8707754993589701623822) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10268893331) (lf 3277149) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 9298122867041077215256) (lf 1368215) (lf 1368215)) (node (lf 12544308438262509879364) (lf 8781289765007005958152) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124990128) (lf 129755660517446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121508719730829) (lf 1026927927625547800) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 1080958479172468766) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846119067) (lf 8190993956846249820172) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 8781442900588476366880) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12953329817) (lf 1135014320024813612) (lf 12953329817) (lf 12953329817)) (node (lf 106115691323553) (lf 9297969755648862617644) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490653) (lf 9445624755439914237964) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002361) (lf 8191345257408394657840) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13490266249) (lf 3424565) (lf 13490266249) (lf 13490266249)) (node (lf 131404458745999) (lf 1135032463510175844) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794255) (lf 1080990367828721736) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 107762474844186) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1261038683667218440) (lf 3178861) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622837) (lf 8412471988117571960860) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755446259734) (lf 7305631303900850290696) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8389599349) (lf 96767358402586) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550765582) (lf 1035935127148740636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7084401006900703232156) (lf 7822284265248361283614) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 121510733455517) (lf 5903651734897633214476) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 9445624766435030515744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503532199) (lf 131954483036212) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 8412553062806469427246) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 120955809267726) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250817) (lf 8781641074365243818044) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8781713137456840015942) (lf 1204359)) (node (lf 12550774947) (lf 131954483134528) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172896167502018) (lf 8412616116499787612212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208364209366475784230) (lf 9445453619753585475598) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 11745353871) (lf 3522881) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766697) (lf 7895909108658213191704) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302181903) (lf 9372081019704308629600) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 1802332) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 9150422815860589019164) (lf 138001528610971) (lf 138001528610971)) (node (lf 14295834777) (lf 7231970428395444469768) (lf 14295834777) (lf 14295834777)) (node (lf 9298276040562678857908) (lf 8117450182627737239578) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022470681) (lf 1135014319085289502) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 8264952085320225423400) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664121374) (lf 103363488743436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14093889002893577273406) (lf 130854501072956) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 1144024264971190283) (lf 15906250925) (lf 15906250925)) (node (lf 8486466157489704943750) (lf 1080987068354265146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8120999977) (lf 7231970431693979353102) (lf 8120999977) (lf 8120999977))) (node (node (lf 96767761825932) (lf 3342673) (lf 96767761825932) (lf 96767761825932)) (node (lf 134153036562613) (lf 7379535382582227583000) (lf 134153036562613) (lf 134153036562613)) (node (lf 22549364808) (lf 7231754255613330292744) (lf 22549364808) (lf 22549364808)) (node (lf 140203773452463) (lf 122058407919676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569869) (lf 3309953) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 9150611967044938924060) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255168603) (lf 9445723832432693313544) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 103364830920736) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805829785) (lf 1144021519011135528) (lf 10805829785) (lf 10805829785)) (node (lf 70922862534705) (lf 9298167911833444024360) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510338141) (lf 8117414146134136815628) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841377) (lf 129757271130206) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1144031966183538774) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514207752328) (lf 1135039060378615872) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941739) (lf 8707854072781503954958) (lf 1941739) (lf 1941739))) (node (node (lf 10671546515) (lf 3211615) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 1080989265095852056) (lf 3825639465) (lf 3825639465)) (node (lf 1531287651155091524) (lf 96766150443016) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007733) (lf 129757136912476) (lf 1007733) (lf 1007733))) (node (node (lf 8117414157133615939724) (lf 1144021517937393688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021037) (lf 6862999530218191224862) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 84671790792716) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 8707709967489032486944) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8265006124671624773784) (lf 954870335063883822) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 8265006130714777223212) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490593) (lf 9445723834631716569100) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358969585) (lf 8781650074967428808752) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 221195) (lf 3408183) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 1135033563021803622) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925339) (lf 1135039060915486792) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 129752707727386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805780631) (lf 3309933) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 8781370829800298774536) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 120956614574106) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 1135014318951071772) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808193998979228) (lf 9371846796239801221150) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139103053717661) (lf 7231817308207136849932) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 9445723845626832846880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 140747018862606) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171700928) (lf 8781541999571487998020) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8707863109667572662340) (lf 155653)) (node (lf 3288670217) (lf 131954483085370) (lf 3288670217) (lf 3288670217)) (node (lf 1630403) (lf 7822257255745224917044) (lf 1630403) (lf 1630403)) (node (lf 134706081079493) (lf 8707556835206096961550) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9887652997285959254020) (lf 3391803) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430824) (lf 139654083887171) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15906611405) (lf 9298185950421209350228) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 103364830920736) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416393353) (lf 3482023) (lf 12416393353) (lf 12416393353)) (node (lf 34638710399003) (lf 6641611578635998052380) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711868629) (lf 108860778528776) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 7231916395095520575514) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365609119) (lf 878304192522305566) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 1135039058096914462) (lf 8523358271) (lf 8523358271)) (node (lf 9298154428528259072156) (lf 8781343810401557757964) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104127525053) (lf 103365904662576) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597603) (lf 3293453) (lf 9445732885811436437596) (lf 1597603)) (node (lf 128655344107682) (lf 963880284506996808) (lf 128655344107682) (lf 128655344107682)) (node (lf 1630279) (lf 1135039059573309492) (lf 1630279) (lf 1630279)) (node (lf 130857387704486) (lf 120955809267726) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10805698701) (lf 3293509) (lf 10805698701) (lf 10805698701)) (node (lf 12953460905) (lf 7379409281792660979736) (lf 12953460905) (lf 12953460905)) (node (lf 16040714439) (lf 1117024664419237990) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 103365904662576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 9371846795140289593372) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711753881) (lf 8191237149027105013768) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 8117459189826991996954) (lf 16712114361) (lf 16712114361))) (node (node (lf 35736342732825) (lf 900827139132686376) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612375) (lf 129751768203276) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887615) (lf 130855037943876) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 1026937276360065108) (lf 130304812916909) (lf 130304812916909)) (node (lf 598087) (lf 1144046259230720058) (lf 598087) (lf 598087)) (node (lf 1621361843396739112) (lf 7305793436785970806798) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 9150422813661565763608) (lf 516119) (lf 516119)) (node (lf 14698586323) (lf 5903597689503081414664) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 120959433146436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506840682651) (lf 878294296514854936) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810925) (lf 1117024659453181980) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853203) (lf 5682236762817187397644) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 129753110380576) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454623) (lf 954870334929666092) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241696) (lf 9150620980841263448104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010329633) (lf 8707745985290935238668) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590881) (lf 7305793455477668479024) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205152083657170950) (lf 3506479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 131956429316192) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 8412724213885960978504) (lf 876635) (lf 876635)) (node (lf 2056427) (lf 9445732842930482954254) (lf 2056427) (lf 2056427))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 16443416773) (lf 122054918258696) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 130857722298476) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 878304192388087836) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 8264979101420431556638) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492374438441861204) (lf 107761535320076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792886373586534460) (lf 8707745996286051516448) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 1144021519413788718) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 1080981569856520236) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564941984) (lf 84671925010446) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224751857) (lf 8191237177614407335996) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 8191345269503022563398) (lf 548871)) (node (lf 828759099802173576) (lf 900825483422752832) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 8486340042399976734772) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370116) (lf 6936696425724523053070) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 918828892453707908) (lf 3522875) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849709) (lf 1144052856904466556) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 1144046261109768278) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 122056528871456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 3539315) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819341499) (lf 8264952078723155656732) (lf 12819341499) (lf 12819341499)) (node (lf 15101255833) (lf 130851011411976) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 8781442897289941483546) (lf 16712114357) (lf 16712114357))) (node (node (lf 7010483411371519295630) (lf 963877533244899358) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 1080958479843557416) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701911) (lf 7231844329804901122060) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513899808129212) (lf 122057602613296) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 1026930679290298440) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 9298023806540972556346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016421) (lf 140747018862606) (lf 8121016421) (lf 8121016421))) (node (node (lf 11879587983) (lf 3162443) (lf 11879587983) (lf 11879587983)) (node (lf 8855301943827497320616) (lf 9297870665461944008728) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040714383) (lf 5239505895649074839560) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 122057602613296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521691) (lf 3383707) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 8486511165991677591580) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117010369560772760) (lf 8191246156226359771144) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 8191345245313766752282) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625612834976808796184) (lf 1026927928699289640) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738356260897) (lf 8412616109902717845544) (lf 35738356260897) (lf 35738356260897)) (node (lf 9371954918371161194702) (lf 7305703363693911605260) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153061709118554334) (lf 129755660517446) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 4899512329) (lf 9371846814931498893376) (lf 4899512329) (lf 4899512329)) (node (lf 8255283307) (lf 9445615749340171108366) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080579607) (lf 3539287) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 1080973871932833816) (lf 1515671) (lf 1515671)) (node (lf 8043744303020015894674) (lf 7305550239107557474312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 140750642741316) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 103914654638221) (lf 954870333587488792) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899516968988) (lf 9372062967922403770396) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846151899) (lf 7231763265011608305676) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607261) (lf 8117360113933724549152) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 12953329821) (lf 131952938606636) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421873) (lf 6862999537914772619308) (lf 106115691421873) (lf 106115691421873)) (node (lf 8657838113) (lf 8191246158425383026700) (lf 8657838113) (lf 8657838113)) (node (lf 14167680482238421467232) (lf 8117459201921619902512) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 13490004101) (lf 3326257) (lf 13490004101) (lf 13490004101)) (node (lf 12819226767) (lf 1035953271707844708) (lf 12819226767) (lf 12819226767)) (node (lf 1794253) (lf 1080989268317077576) (lf 1794253) (lf 1794253)) (node (lf 68726792478765) (lf 1261594) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10330428900450345598984) (lf 3211625) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526453) (lf 6641584557038233780252) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 84671522357256) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915343) (lf 963877533110681628) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 9150422816960100646942) (lf 139100905971885) (lf 139100905971885)) (node (lf 12839492374438441811996) (lf 129751768203276) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 8191246169420499304480) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11342766243) (lf 954870335466537012) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1135039059036438572) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772459235) (lf 103363622961166) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686273) (lf 8191246184813662093372) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8707863110767084290118) (lf 1204357)) (node (lf 828759099802173576) (lf 1008913531800387648) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024071) (lf 8191075022739054264334) (lf 6913024071) (lf 6913024071))) (node (node (lf 9961593105864873598986) (lf 3408193) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953460911) (lf 6641530511643681980440) (lf 12953460911) (lf 12953460911)) (node (lf 647183) (lf 1117024664016584800) (lf 647183) (lf 647183)) (node (lf 9298240007368015970476) (lf 1540156) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85232590957988797898440714) (lf 3424633) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393243) (lf 7379535384781250838556) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950549) (lf 8117360100739585015816) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 8707709964190497603610) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 131951999082526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 6862999535715749363752) (lf 12953575599) (lf 12953575599)) (node (lf 69825364418591) (lf 8707583855704349605900) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 108864268189756) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865974057410572) (lf 1117002671837872200) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7896134315035445444742) (lf 8486466146488078221370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121016361) (lf 8191147080333092323342) (lf 8121016361) (lf 8121016361))) (node (node (lf 11879587977) (lf 3244369) (lf 11879587977) (lf 11879587977)) (node (lf 169332575764533) (lf 1080958478769815576) (lf 169332575764533) (lf 169332575764533)) (node (lf 184724396556360) (lf 76974940848136) (lf 184724396556360) (lf 184724396556360)) (node (lf 132507191861423) (lf 107764756545596) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 33537319477261) (lf 3539327) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 9371954881531346681884) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376104027) (lf 8191345235418162102280) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 8781650062872800903194) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 131954482937896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 9298059825442386935848) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918370892693662) (lf 8781442889593360089100) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555359906676926) (lf 129757136912476) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208351879) (lf 3326241) (lf 11208351879) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 131955758227542) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8781541969884674048014) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3293533) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 8412724187497681911832) (lf 104465954029718) (lf 104465954029718)) (node (lf 1531274456545771588) (lf 84671522357256) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1153054011731837104) (lf 130855172161606) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 846764701413228684) (lf 131954482806808) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472891) (lf 6641611579735509680158) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 8707502790911056789516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 7231970441589584003104) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15100813465) (lf 1144021519279570988) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744817) (lf 7084387488397454164012) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212065) (lf 8191345237617185357836) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002353) (lf 8707854091473201627184) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7379454317793297612932) (lf 3506485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8781505959783715618958) (lf 1144039662764933220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925327) (lf 9150620998433449492552) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 108861986488346) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10330428900450345598984) (lf 3195245) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 8486258964412544385052) (lf 12953526441) (lf 12953526441)) (node (lf 14430134471) (lf 8117288043145546956808) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 103364428267546) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615255) (lf 131951864864796) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 8412580075608140677150) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103053766813) (lf 84671790792716) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 8191345248612301635616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419427) (lf 1116999922052169780) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 8486340039101441851438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8634112179769926238370) (lf 122055320911886) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956119745) (lf 8117459212916736180292) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 9445795924111591833670) (lf 1335431)) (node (lf 15772115117) (lf 1116999922857476160) (lf 15772115117) (lf 15772115117)) (node (lf 7822338331541218279556) (lf 9371846808334429126708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 96766553096206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13892837519) (lf 3547567) (lf 13892837519) (lf 13892837519)) (node (lf 11879686313) (lf 8486204919017992585240) (lf 11879686313) (lf 11879686313)) (node (lf 7449862223) (lf 1080990369707769956) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 1818718) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 9297996768450533867548) (lf 16845856923) (lf 16845856923)) (node (lf 16711852185) (lf 7305757404690416893960) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 8191237158922709663770) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 1144021518340046878) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 7896044225443127574568) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424395685918) (lf 107761535320076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093889002892771967038) (lf 108864805060676) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 1543577607) (lf 1543577607)) (node (lf 12684992653) (lf 1144024264971190339) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 6778593321) (lf 7305757407988951777294) (lf 6778593321) (lf 6778593321))) (node (node (lf 96767761825928) (lf 3391829) (lf 96767761825928) (lf 96767761825928)) (node (lf 16376070325) (lf 7822257240352062128152) (lf 16376070325) (lf 16376070325)) (node (lf 5839167571) (lf 7305541231908302716936) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017742) (lf 129754989428796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478164998020239958042) (lf 107212987154443) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221912093) (lf 9298185919634883772444) (lf 35738221912093) (lf 35738221912093)) (node (lf 6376087579) (lf 8707863076682223829000) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 107762877497376) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 878300894926897196) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862534689) (lf 8486529186987256873000) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010329693) (lf 8781496932788888633356) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 130856782774366) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1026943873429831776) (lf 11879702695) (lf 11879702695)) (node (lf 647235) (lf 1144046259633373248) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 8781641049076476379150) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3277151) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 1144046256949018648) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 130856648556636) (lf 958547) (lf 958547))) (node (node (lf 990895282651873420) (lf 878288799225069596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021021) (lf 8264952079822667284510) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 87970325725196) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 8781496943784004911136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 1080969475228434476) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821469) (lf 8707863078881247084556) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969537) (lf 9445732861622180626480) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053962173398220994) (lf 1144046260170244168) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127639781) (lf 130852219371546) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893321) (lf 3342701) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 9445453616455050592264) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 122056126218266) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357582479) (lf 1144021518205829148) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 9298122870339612098590) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344076) (lf 7305604284502109274124) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 8707863089876363362336) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8486285992611741450374) (lf 900827140340645946) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1080987067548958766) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 84671925010446) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171569856) (lf 9445624786226239815748) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 8781650085962545086532) (lf 548869)) (node (lf 3825541129) (lf 1116999922454822970) (lf 3825541129) (lf 3825541129)) (node (lf 1728707) (lf 7896044232040197341236) (lf 1728707) (lf 1728707)) (node (lf 1099008066820260036) (lf 9445426598155821203470) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11610988677) (lf 3440955) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381414440) (lf 139654084452478) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832738445) (lf 1144046260975550548) (lf 14832738445) (lf 14832738445)) (node (lf 132507057627309) (lf 107762877497376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 828750302635278472) (lf 3391859) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414197357364871227) (lf 6862972507520915324956) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14430150809) (lf 120955406614536) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 7305703371390492999706) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076303) (lf 878307491057238046) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 1144046257351671838) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976408625308) (lf 9445426597056309575692) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 107763951239216) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 873787397950718084) (lf 3326221) (lf 8781713149551467921500) (lf 873787397950718084)) (node (lf 128655344124066) (lf 1008916274136809483) (lf 128655344124066) (lf 128655344124066)) (node (lf 56630687899719) (lf 1144046258828066868) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008761233574) (lf 122055320911886) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 11879440525) (lf 3342661) (lf 11879440525) (lf 11879440525)) (node (lf 132504104607913) (lf 7895918115857467949080) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893165199) (lf 1135043461646352504) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538449985582) (lf 107763951239216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 8412670146501176623132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867253227720) (lf 8781532959386884407304) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018041) (lf 8191246166121964421146) (lf 17249018041) (lf 17249018041))) (node (node (lf 53328528777241) (lf 954870334661230632) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751483038) (lf 7379562412976084877352) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612319) (lf 130851279847436) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 140750642741316) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 1035944475614822484) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528713) (lf 9298276008120105762874) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843262521384) (lf 8117450176030667472910) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 14161240211) (lf 3408215) (lf 14161240211) (lf 14161240211)) (node (lf 1396149973103722518) (lf 9297996766251510611992) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 122058944790596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103914386186381) (lf 878304192119652376) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 1135039057962696732) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846135515) (lf 78074720927756) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 130852622024736) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813401) (lf 963877534184423468) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288176160) (lf 1117024660258488360) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8657838173) (lf 8781532961585907662860) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590849) (lf 8117450194722365145136) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205152083657170948) (lf 3178801) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 1117015865977405536) (lf 131403519221903) (lf 131403519221903)) (node (lf 12175328519692063621130) (lf 1080987069293789256) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1941613) (lf 8781713106670514438158) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8486213928416270598172) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 129751499767816) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472877) (lf 8412553054010376405022) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839366271999406669852) (lf 108861046964236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768237) (lf 8781532972581023940640) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3154452519) (lf 878304193998700596) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 1080987067414741036) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 87970459942926) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 8707746011679214305340) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8707854103567829532742) (lf 548883)) (node (lf 101166882300070) (lf 900827140743299136) (lf 101166882300070) (lf 101166882300070)) (node (lf 11953940565910847266882) (lf 1080966177230372916) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008066820260036) (lf 7231844330904412749838) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1171471) (lf 3277117) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 5829873772398985314328) (lf 106114751783081) (lf 106114751783081)) (node (lf 647239) (lf 1080989269927690336) (lf 647239) (lf 647239)) (node (lf 9298240007368016167116) (lf 129753110380576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528627387) (lf 8486313007608072929308) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711868617) (lf 140746616209416) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 7231970438291049119770) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 1008913529518686238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 6862972514117985091624) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001951) (lf 7305631306099873546252) (lf 53332690001951) (lf 53332690001951)) (node (lf 9335178535360133824700) (lf 129754184122416) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3260687) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 1035937878545055816) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 8412616119798322495546) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 7231916388498450808846) (lf 6913040457) (lf 6913040457))) (node (node (lf 10805682313) (lf 3195211) (lf 10805682313) (lf 10805682313)) (node (lf 1482805) (lf 6862945483724127797272) (lf 1482805) (lf 1482805)) (node (lf 1071978770998018190) (lf 76974940848136) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192058031) (lf 129754184122416) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 33537051025421) (lf 3408255) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1080987066340999196) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867253129368) (lf 8707754990291166740488) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 8781641055673546145818) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756950164884652056) (lf 1035935127954047016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583841) (lf 8486403086197690269736) (lf 70922862583841) (lf 70922862583841)) (node (lf 8265145767599913156766) (lf 8117360102938608271372) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153061709118554302) (lf 130855172161606) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 11208302727) (lf 3211553) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1144030866671910996) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899512329) (lf 1080980471687053376) (lf 4899512329) (lf 4899512329)) (node (lf 7449960547) (lf 8117459183229922230286) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3178845) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9371846792941266337816) (lf 1564839) (lf 1564839)) (node (lf 1744981) (lf 8117206978352254140424) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 120959567364166) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506840682637) (lf 963877532842246168) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187765) (lf 9372080982320913285148) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 7305550241306580729868) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 8191147090228696973344) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15100813469) (lf 131954482970668) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421857) (lf 7084360466799689891884) (lf 106115691421857) (lf 106115691421857)) (node (lf 12987084341976450695200) (lf 8707754992490189996044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14167680482238421270592) (lf 8191246178216592326704) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11342651529) (lf 3375413) (lf 11342651529) (lf 11342651529)) (node (lf 16040583343) (lf 131956697751652) (lf 16040583343) (lf 16040583343)) (node (lf 1925325) (lf 9150611991234194735176) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 96767358402586) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1261025489527685128) (lf 3309929) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 1540282755446358038) (lf 6936669400828223897608) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 137455329886418) (lf 8117288053041151606810) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 52228882882575) (lf 1008913529384468508) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 9297996769550045495326) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218715) (lf 130851279847436) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 8707755003485306273824) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 1144046258291195948) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789603) (lf 107761669537806) (lf 15369789603) (lf 15369789603)) (node (lf 141304224555201) (lf 8781541995173441486908) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8781650087062056714310) (lf 1335429)) (node (lf 101166882300040) (lf 1026927930309902400) (lf 101166882300040) (lf 101166882300040)) (node (lf 11953940565910645915652) (lf 1080969475765305396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 8707583856803861233678) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723245044522893318) (lf 3440961) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607919) (lf 6862891440528599253016) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 1135039062526099552) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 1605700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 8486340029205837201436) (lf 12819325083) (lf 12819325083)) (node (lf 15101239449) (lf 8191147077034557440008) (lf 15101239449) (lf 15101239449)) (node (lf 16443547829) (lf 8781496940485470027802) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 131954482855966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7084360464600666636328) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664186958) (lf 8781370831999322030092) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14093889002893577404510) (lf 120958896275516) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 107761535877253) (lf 3375385) (lf 107761535877253) (lf 107761535877253)) (node (lf 12685025453) (lf 1135017065582231619) (lf 12685025453) (lf 12685025453)) (node (lf 8486430125394151096454) (lf 9150548933142830039098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912811049) (lf 8707655914397899292686) (lf 6912811049) (lf 6912811049))) (node (node (lf 87970460827784) (lf 3260753) (lf 87970460827784) (lf 87970460827784)) (node (lf 12617973941) (lf 6862999526919656341528) (lf 12617973941) (lf 12617973941)) (node (lf 22549217352) (lf 6493884492663606050824) (lf 22549217352) (lf 22549217352)) (node (lf 140203773485287) (lf 108864268189756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129505521677) (lf 3211649) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977645) (lf 8486529180390187106332) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869851) (lf 8707854069482969071624) (lf 6241869851) (lf 6241869851)) (node (lf 8255266875) (lf 8781713113267584204826) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805829789) (lf 1116999921246863400) (lf 10805829789) (lf 10805829789)) (node (lf 70922862567473) (lf 9371846801737359360040) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371950412022486253726) (lf 7231970430594467725324) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105473) (lf 130856648556636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3359011) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567662002214) (lf 1117010368419266646) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512009) (lf 1080989267780206656) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 9445624756539425865742) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3342685) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 1080987066072563736) (lf 1515577) (lf 1515577)) (node (lf 1531287651155091538) (lf 87970057289736) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140753663541424) (lf 140750776959046) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 990879889489084556) (lf 1116999920173121560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139100906021045) (lf 6862972508620426952734) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 8781289767206029213708) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7305757417884556427296) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454617) (lf 878307492130979886) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 1080966176693501996) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821471) (lf 8707854071681992327180) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 8781641067768174051376) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106507) (lf 3522869) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 131956831969382) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 9371981927318366765128) (lf 1794243) (lf 1794243)) (node (lf 1639378441399468076) (lf 120956614574106) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1261038684137005064) (lf 3244397) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12953526425) (lf 1080956280014962716) (lf 12953526425) (lf 12953526425)) (node (lf 14967038151) (lf 8191075019440519381000) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 107762474844186) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615247) (lf 131954482839580) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 1080969474288910366) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103322218701) (lf 6493947545257412608012) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719037) (lf 8707854082677108604960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515811) (lf 1135014320561684532) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 9150422825756193669166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069)) (node (lf 141303419248833) (lf 8191246189211708604484) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 9445804931310846591046) (lf 1597575)) (node (lf 102266259734690) (lf 1135014321366990912) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412634141899923931268) (lf 1080987067951611956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 103363622961166) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 13892968591) (lf 3178821) (lf 13892968591) (lf 13892968591)) (node (lf 12953460909) (lf 1080949682676662296) (lf 12953460909) (lf 12953460909)) (node (lf 6375989263) (lf 9150621013826612281444) (lf 6375989263) (lf 6375989263)) (node (lf 69826438324271) (lf 1933420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004373065261210) (lf 8265006121918684200988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711950537) (lf 8117414143935113560072) (lf 16711950537) (lf 16711950537)) (node (lf 8658034745) (lf 8707745992987516633114) (lf 8658034745) (lf 8658034745))) (node (node (lf 35736342749209) (lf 878300894658461736) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 8264979106917989695528) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 108861046964236) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985967) (lf 120959433146436) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 1144024269602144328) (lf 15906349229) (lf 15906349229)) (node (lf 4899528773) (lf 9298167921729048674362) (lf 4899528773) (lf 4899528773)) (node (lf 8120770601) (lf 8117414147233648443406) (lf 8120770601) (lf 8120770601))) (node (node (lf 96767761809544) (lf 3424597) (lf 96767761809544) (lf 96767761809544)) (node (lf 16376103093) (lf 7896044216647034552344) (lf 16376103093) (lf 16376103093)) (node (lf 6107603027) (lf 8117197971152999383048) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017710) (lf 130854501072956) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020239958028) (lf 136352529055755) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 68723839311917) (lf 1080990364875931676) (lf 68723839311917) (lf 68723839311917)) (node (lf 6107586587) (lf 8781650052977196253192) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 108862389141536) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 878304193461829676) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 1080989266169593896) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051105) (lf 7305793435686459179020) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808609) (lf 140752387571806) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 40134926082057) (lf 3408175) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 1035951072684589152) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 9371900862525073948744) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 9445723835731228196878) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 140752253354076) (lf 1007699) (lf 1007699))) (node (node (lf 990895282853224588) (lf 878294296783290396) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557138605) (lf 1080962877219045406) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555767837) (lf 1146892) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 7305793446681575456800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 159435763007523) (lf 131954482987054) (lf 159435763007523) (lf 159435763007523)) (node (lf 106115557105825) (lf 9298023798844391161900) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101304993) (lf 8781650055176219508748) (lf 15101304993) (lf 15101304993)) (node (lf 141304358904033) (lf 8781713125362212110384) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1206980094170578948) (lf 3506487) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416605737) (lf 136355549569144) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832738501) (lf 9372081006510169096264) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 140747824168986) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3162479) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 7084324429206577840156) (lf 16711622809) (lf 16711622809)) (node (lf 999917328870719638) (lf 96766150443016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566517) (lf 129752707727386) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326807) (lf 878294296917508126) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 8412724190796216795166) (lf 4362592315) (lf 4362592315)) (node (lf 8265136760400524181660) (lf 8117261023746805940236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 8781650066171335786528) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1384489) (lf 963877535123947578) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 1144046258425413678) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 6493947546356924235790) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 8191345268403510935620) (lf 9482770506746634698944) (lf 9482770506746634698944)))))))
set_option maxRecDepth 524288 in
private def p36088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x386416a810322b71c9c297510f91e623ec48e88df108220948875159a2c6020221bcffb091e1244249849508c2117c8a79159086e3b4402b8df4886f10dc76850998eb208c409d8e418cea4144041443788fe120c2dc846b08d2114c21a843709ea13ec8ad84cf0a0a1394771861d0c421bbc3cf91650ffa20043a5876b22be1b3472090991cc2396471a822d0ad619d446ad13b11a9457e05480ad22bd45961eb83e905a9457e3a5915f1d59458e8288674a2bf3b846b5822f0cea23ec46f8825010200ac672515b8b72456c771515d8da608145d8515b88d611a4229843509f613d421b84830c3a1884237846922b64574393872305aa1bbc8af916184de1b0a8afc46f08da1f9418c8748a2bb14c4081810105aa0f5c40086cd0d5e02e489f9042a2b71e7c3d286ef05aa1c8c0818530a2b312448ac85c91d19456623f8ed8a10b00ac1029084a29b09c4050514b83fe0a1a801c8030d661ff27fdc48f092212c42498495090212242429003229a3fec72490071ffe3fdc6e180570d9217247b18271208605dc0db8f1d02622c8a7fdd0030902123c24a85b908de11b4234914b1ff61b243d185b30d86026c27b8e44a0071214240848f092212542dc846d08d245448ab90031c8e3fd42e691471ec1455e24784950b7211b423485c70b9239347fe91471ed1454680485c71ffd45362428481091e124424984950b7211bc234914d22a239248038fff1fee015c36485c91ec609c482186c10d860e940be81bb085e188416a87270a55455646f886aa2a31214240848f092a16e4237846d08d2452c7fd86c90f4616cc35e842f1c8a3fd40c185c91ebd3fee247849309ee3fea8a6d14d22a1454e3d187f8a2a312048a7c4911d8d4536281914b890a120424984950b7211b423485af0b5a1e8c8a4d0011c9617240c18f66a28f13dc8a2c1830b5d4436017910ca28700548a0c489011941d62429074a27f05f40c082d4a27b172425d513b91be23ea2dac483011916c62da84730b6144e623a847b0b5d1aae35886ab08f921e61cf8878a26f1cfc3c4513580661164210421585fa085215dc2f1057544ce16682c9032d44c62ea8582a25f2284459512d805e44ae04084b52253209c44888baa1cb0e641f74819921e2062495d0e51255449e48f88f4a17f42fc15951258e16446a891c3990fc20fd2890c10d0611447e16682c903194476496892aa2370bf439451198a7a05b4088511785a20fd288ac1d107e5444e0e683f2a223442c040510f80fe001408848a1923e2282886c07f0822442e4138891114d442646c891d1161226e44d889d125121ce48b8872910724b44415107826239ca882c1f30c4d440e1688106a2033a1c6b28871825239ca406c80d10e20aca87fc0d1097a13c287ed0cb056543ee27b85aea1f304040ed50f789ba1bba87ac2fd216543ce375878aa1e30e8c36050ef85ea0e6415383ee918b439446248778e260af2408c81110ed43b639c87aca1d7249445e50e9a1aa03ca1b1c36305da439e38982baa1cb24b448850e3901a221418350e18d0a1e3286fc55f21bb043473b50db912e245648b8914a1b31c3c3c550d781ea4356407891883270bb415d418f831e0b440c950d385461b62738ce7102623ae2868c811113542d685a80f49077245c41d50cf8e1243041658728a19b1c341798728a197430c07850c9924a20e2863c83701e143168518836a18742f441c50c18bd6189a85fc895217b249443848798e8a1ec2409c81310f20b1a475c92d11d542ee2e38e9aa173017c66f844119c142de078905b858e416c41b462983f21abc31450b59076245c44b50b38e0e1ca2858c1371cd542be39c86eea15b1c5c15e489391260f02855c10100e920f609881291d15203e407883ca1531d1437750a7870e42963988306a14724b446250a18e721eba3c8c549023d1e363c886e30f192e5e17282df172d427e387878f213b1ba4304509b8e221e3a308c38107920b1c82d88928c1707dc2f9862487ef182c372861087e70fdc16483f284270b241678212994f316465387bd195142666a98e590276390284bc7150c0d0f9e1cc87b087ab0f9c1ea82d4a12b13dc21a5093a0fe17f4477c8a50c86202e40588eea12341f483f88f7211f243c451508d859e0fba820c0352081422e12c82c710c2245c43e4863880a10da10bc90510c5084610882cb042d42260fc90878bd61892842c08121070a04831c81f123e21a2224c44920c542061028280a0ff0fec2fe802d0825202604088211012228c209507d8bfa19ca83dc0830ad241e641190779202234a83ac65b08f941ce32a847ca0e3078c377506f84821a4a836c54b0ddd41ae1288092a0d3196c1208694a0cf153c23e506583da083a040c0770101418e0208062812701e4049506185ee0fd282fc925120d22a648e88a8a0bb0b1c437905b925a21e282cc0470125415e40e8829923a20a207cc0f905a9415648e8840a0a7210c48f882aa0a323ec46f8824a09f0b0c16283c4a09b157437e875e91cf23a4473504b86fe0c941835049897a13ba823c1f305a941161cf8745063d410e25680a0a083120c20f503f8706068c1e4503d8d7640ee0fc862aa07332943188bc6a06f07cc312503589fe036429850338112092a818c37f07022fda817c059087540b616c832307852ae616c82e31571) (ReplayFast.packedGroup 6 0x23cc47a88f9123a247c4808841109e21a44478113022206b41418287069a0c1406081e705b6096c079883b10c10d2e258816117b609dc1a58135025635f21a5c46308c20d2c6be8e411e510d2e230834b1a5b118c22f88f3123a2104089827119e70c0c49bc6610496088a47bc4b102c2118c22f918119e645dc0518d8f025e443a468c91f11a103a6258849509262f6c23080e9069719d476942038cc21b0a074c18702c223d447c891f1202213c434888f1d120ed4141828703ce080c074812b1ce903a60d6834b01d20e1c469c8a3122e218412d48a390fa0b1a3c4c661044e009423e45db89263b52258c49509262f6c248848d08c2117c3c489371caa394c7288e571c7a3d5c3d186751c9e23d447b88f9123e243c480886911da228c4698d2d1c22176c2d9847708da11ec2a78e03026615a42b584b1099e123423184612132353c77680af19993bb6840824d0d8e184c83f82051c8a190c01a85f7084534b622f919a926f3adc2498bdb0f121244246846308c224dc0548eed1a5e34b46959099014a32f2776c93717b612447fd8eed202a46340528dcc9ff72f6c3c480a51ff53bb6249849117b61e2449b91990bb60294249848d22fa3bb448f87a3102e16cc23b846d08f6153c8ce8dcf201e00ac83d84b104e2028401c919f840a018a8cec48d08c2117c33a918d11ee23e46e58d7d121e240409988a311a615ac2b484cf096209c405086c700260154860907f084636fa8ccc48d014a3bb47fd8f57202a46346e64ffba03a46346e94eeda03646346e84937892a124c5ed878909221234230845f233201f40518eed126e34bc69686751ff634aa776ceed08c22f6c7698675076a23d448f886922fd466e2e491909ff7172409c88f920ee15a27b9c0a1003e3dc6330847c9ddb124c5ed8789092212347b98f6f23023db47b887a311ee23e448789011146234c7768f5f8bae16ca776c48d09223db42498f710f463fec7b5845f08ee11b423d854f1dda04cc2b4856b0962133c13880a10d8e004c02a90c120fe108c7af519984ee12348c783b522fa247c4348283049a465e0509195809602fa8bec46111ea19d48be4d2d9a5a34c46998f578a861e8c7ab518f8922124c246846308c23dcc7b68f7122f21e8c7b58ffb8a863d5e2e985b297b73e541168fac926f38446c780a319e51e262308ed30cea125413b918f17b638f41db8789199a24dc0578e10926f12542488e5111f2240446988f5123e24dc246845f0b9a1f3c3c98f572322393a7abc5431ff51e2624a84911ca2124c72a88f91202234c47a891f126e22cc3db848d08be017405e85d90f12393c3c685c70aca12ec3e88c55099e10f438e81d30a611e26243814f0a8616cc2bf85830f521c443c44bdba31e1184769867511f2240446988f5123e1edc13b8f570146347405283f310d209dc246845f076e0a0c12680a10146006c00f8cf30b9a2f6c6959191827215a25edccf30b9a124469687b7091a17445ed4f57a31e02942308ed30cea23d448f88b323223d5c2e6919388a212ea8c8c4611da619d447a891f10d20edc8bfc205050d2f6e2438bdb01122c7c3c8917f1eda04ac793518f892a37c42308ed30cea23d448f8869091a463c8c480a919c146268c5804b231202828c7ced31ace46360158fdca31709dc05f5189849a0a0c1db83bf1ead45fe2a1917ea30f1984113517d9b9e118c40f917d010604d40548f6ea30b04d404151838a9e047a83dc46308be04ec83d518188c23dbc7ab822d0ce945fe2d98c530d561b528bec81f11ea118433a8d2f1b9e45ee0158080a2e312ec1439151a2aa22e27fdc5d10b653f76230915888bb12c4231845d0b72160c2c08437099e443272cc5fd1f8123be47784129c0f01fc40e881f123a247c42088170222002c0314437a2a211fc70384951be610dc8a8917100ae11ac2348fdc886f454423f8e0722e210dc7fd8491096212548128e590b9a114c7ba80ad0db23f4c05491731a6945468b88491092a45442e68ec70b723a1c236846909ee16bc0c18deea2af138c392852aa2a310dc7664e6583064532703d171086e3fec24884b1092612542ab85c70b92381c8ab91509c0f16e470380571cca11ac2348f811fbb114c84a4e658b72399422980ad01523f7436c8d4122e708148a3c211176139962368469228d381e241846d08d611a46ac8e691cca386c27b84530b5e16b4219817b0d5a381c09881b7164545c621b848f22e2171c76b5171891e45c47ce516f8056018a8a4c311024110de21b914922e645ba8bccf6f2132363a8b9c48f092612548b885c922e545de0c181871dd945ce8b98ed4a2eb071c298517388d211b42dc87a30b66388c0c18e88a2e311fc2478ecea2df45242478ec29ff336fc7fc846f08d20c841188083103a24744208113060609c4111915f8d861b341255149a2be10dc24985b908da11a48a4847f090e371c3d1916789ee16b28a4c43709ee10dc24984950b7211b423584690b5e16b43d191490906355c22980570869452624984952291457e21b8ffb092612542dc915f22cd45b60198074a2d71dac3bb86eea2d3014422a8862a2cf11b4235846909ee16b43d1916700ae42542298ecaa2cf392c23f8e5ca2bf01f424984950b7211b423584690aae172424584f708a616b421984350f461e9c0fd805700b2)) (q (ReplayFast.packedGroup 6 0x11fc1a551a1894643ea8cfc46908e615fa481c8df1205467620184e10845466e3ca86a6a28b12ac2a185d522894666019847f0806138422c841ca32f1cfc112404f809a013a8c4c0772311013e02782d4a31f1d2c43ec5f70ced2186163887d122e218412b518d8952150c2ea85aea30310fc0179181096d462601591889037224440d5189a30245e28c2c1450f214606459881f00fd45fe22284b6a2f3111c25b51778b8212e2898c66104c60882864c7590ad14246020916ea0bf0b1c370905f10f5418e2a286eea03b411447d4ffb85fe2002440c2c7113a2202421c91f10853c4e3318ffa9dd30b5402a8269014135e67748d8b1af204b46dd4ee99dd204a409b8f129dd33d640988ee8a0370814032500f902e207e48f881e9feb101c23e4f73942a28843df8a1c9edf1acc3c44f2d9e5a37540998d809e5b04bc09d8f2c9ed71d0c3d84f5f8eb219d27abc02b040a020483182869c0f00ac7034eefa0c60a0a72fc26d05a934be1cb8d2f032935fe1ce831e9ae735cc09a812b027235fa72bc271208535ce72b813b026635ca72bcd91025e3bba720c6e90cbe189c3634d2f859a0fb23a9c7530eb2397a696c6650ddd030624780c099e71984111486d912221b265ec4c30ddd241e48386e097b7006c09248f984e219848a6484d91d22132404c02f0bfa202247ac5671193234445940c181823ada435c8f5123e22ca033c7ff1a5a1b0a032c0670002019242ac24d2109214e1d287b0909f24544724305922e2322089c4090cc611f2074c6650cc61bba060c1130182125424880e922ee213c0528304909f40343ac9014860b030424a80e922ee2f6c089830502c2213c7b7900f076a172409c907d0146214c69788df10d645fa427c7591d9d0c16060849501d245dc1828bdb0226028c42788551ede403c69783b511f123ee138820291f30814228828722a244f242ac759202634ac24990110f46123423082710142007c02a85d7002616cc2d8847b0d8e430422890911fea107c2818422909f1234182849308da215480d884f203921562368493091a1d648089013109f1e8c7af40e98922125408980c10e96121c074814f08ba0294728445d8a8644c2074c45d01d121062ee8582904f22ec2edc89110a91176089848709261254060874b091a150c22e8e531caa1d4c72b85d31eae1e8c2c1857d0b5a0524070818d072e33c222ec493022603043a5845d031643242438277091a3b542ed8ed68cbb118c23e45db8a86174c3d1857d0b5a130c28284e30ffa0fb4165846308fa102431382710d8d118e32f865d0ddd117608985430bb6121c24682711ee5044e06084b108ba209c24a84930922044c8bb88f908c6060c0548cbd0056020440f891f102e123413880a10072122e228919e88c7118c2308e40860b1d4c3aa900e8227030422e8827096209dc246846308be125424988f91ed60ed409a8305104a207440f88df123a247c4358841109e0a0c1269177091623ec8cb8161030e41f42e48f2519e6044a8bbce530eb2393a413cdcf0eb2372a245c45d0916102c21b8f6b103e209c48f8161109e41f27b5c46308c245e47b5507d876a06c2413c45d0916102c21b8827112222ec25d881f123e213c41288df10d612c42469189231e0ed40da8283050e093402f80a1009632f222ec0c108ba41f4074514d844e0074050507d892a37c4249907d21931d4c769507d891a060c76a8f571dad33c628287fc88bb33c422e88fb8962124480a846109223db46e68305104a237c47d86730bee04d413b80bf20fa2146201803308b2107a22ec27710a202fc7b784b11b9e125472980c10e96012c22e485181821d4c2498cf109621d2c13b848d017602fc0258e8908ba150c6e98dd10ba63d5c864858288bb0ed44288543091a0c14412881f11be247c435884f050609340508161030e06c40aa845c99e311fc67884b109223db46e69015026a41f2678c277017621448bb80bf009611b425880c10e9612342318cf11ede373c1da808308ba209440f88df123e21ac4278ff9850606c41268161014133c624982770176214405f804b08fe12c406087531f5e45340b0818719e212c42308ff8a2ef11fc258812722ee41f42489014a0fb118c23084911b9a3fdc041882511be23ec83e517d8926124480b5177824e09dc05d80bf009612c4246846322ee3dbc6e783b50106209446f886b0506093405090c9830e055245ed0c9117945de13b80bb017e124c7d780c10ea6049c025847f096209dc230914d02c2061c6788ff9a2ee3fe483e8f18a2ef118483e8ffc9ff31184231845f0f4641f47fc514d891a4532887c2051a094206011847ca0f7153c0904ffb83c6089a776c7ab0b65390680a9099201932f62318461197a34bc84c8d2a9c7b1e8c361495d92ba07044b34e1188fa380e20486ee9b1f150c7b84d7d8b7a15a2696c24d07520a0a678c46311f634b446f8d7d104a020a47cc46308c2406c6e89099202123de00a8122911f093484048519ace04d474444b1845a08ac6e7434d9122209a060c0c1092a37c21a5c4e10afd0c162319184818312c424880c104b7060c76840c19d6e0304074c4911da1030607480c0835b240442840c197b612c40b081870bb623dc1a581ad025603020d6c0a319e1030623080c10cea028c69740c1876a124c24a846308be) (q (ReplayFast.packedGroup 6 0x1374271921ea58f4b1489492b4a58b00ac961c13700fd4b0640d84b4a57f152409152bd820603ec16a51d1a3a222c295dc83311754ae641a88b0a56f058c04852b58b9212d240dc81b11754ace06188068893112421652b18ef215f2957c8ab11694ab6894807ea55723242b652a9805619cc828d05101014a9e0158909254b44a404052a38a6e119a224c63108914a861408095253f20a4433529d8ba6160a32ec4050cb94a6e2a78194a533195436152978e2e0ae294ac73f063d422e1c3908aa527206c0315291803a0882947c5eb0ddd49a62a69268a51b15342a5926ca51719a42335289808e126c048528789f610d2942c883060d454e3669152a507166427584348cbb129432e528184a2025293fc051080a115c47d506b894241aa93ec25120b220b4455902ca4f71d442e5856ca4f317c421d52778b0615fc388873b0ddd1ade2a184f70ba210ec35b85aca4eb1d141cf87aea4e710f447d52718cca4772937c5530aa249b630186050ddd49ae07f923f1066235a934c66508f9499e4818830a4cb058c49c52638292497a930c4e108a6107292fc239011949762e8857ca4b7121434952598c9619ca924c0e700e904160198403090246bc20e8603242a49248ee40fd820a03f416a4e118a8612142e8857f0b06138c26e876d243e38428d9c537248e16fc82a91b2a4af1c3c30452558a8641d2929c49d106949469108084a49f269431d8a34a49b150c2e8857e9cbf09a472f524b8312062c16a40ff8b7e03fa924c55308f913f627e84cca48f059429e8110a48b17742be40558c1610ea029c05300aa0b522a0c4a7080a41d229fc53f0a82135c43dc8c110f5490e25e84ef09ae43ac4635205880a4812417c1ad105d490602d82d4a47f127c0b48090a47b024482b807ea0cf1954833523b8076018291cc02f0bfa48de910807ea46b19848335233844208940f79231873609d22dec5bd0ac948ae244922aa45f00d412085b4a45b088400b808ca457090404645f583c617d2914c25d0441489e24f816d012948964099223906e03d224cc5e10b0510a624c8617085148868858412a43f196432b86eea4171214905521d8e2e0afa8fbc655045247dc34a870f2262486e0f1860ca4331b3c3bc8694a42f10b412686130d81485632c865723b9484e83186ef0cb211f2908c5f70825483e23388daa41b100c240847ca4171a4c34b87790dad48262a9831d0245481e11d8692a3f3127c8fc52058caa468a901c5470a920c7a807d17b201e45ba900c65b047608828ffc177014147f62a886eea3f712143478ff58efe1db48318ff50ddd47e60b68090a3ef08a432d8692a3d7107c20e91eb08f947d640f8084a3e71dcc37751f1890a47be3bc868ea3db1e7c8ee51eb8a9a180c8ee485590aa47928f4c8031002479e39c87b4a3cb06dc05051e3873e1d143da502d893240b28f0c46908ea1a4a8efc6550d961a4a8d8c4a12361477626f84e50ddd03fe29a856681f303fc07c51db869a01fa8ecc39b063d475e08c85510aa641c411251d58902181434b87110845474e3a38d7ea3a320a404851cf859e083a8e6c71509d1472e3a88676a393228483f51c7847244c2833c4a920cd471604991c39062455414051c1849a024a8dfc41d237b1c5430451bb88b210728dcc7510ce946de2838434a36b13dc21951b3919e159a8d8c03b20d546260988082a2ff17642d7517d894e015c12680a0a2f319d42328568a233005c110510d8e1217ac30450fba1a21b8284ac7a30ffd003e82a8537001e0442849c8a31261003e0078834a05b185c2164eed8bc61b42446c88d060d24ee015807e927300ec048492d845e45ea492c4a50869248e01d80929137226c3af491f894e015c050491d81020004049491782da23fc353c00b0121082e32582510d4d0826104820b05a9243e251854321f523be1fd88ee921b01dc886490b891e4622484c48f22fd241e247917890130fec4044905889e424a480c4a91dd923fe03d911891f7128c84a441187f6104220ac3fb0829105e1fd8416881f0fec207441387f6104a08ac07b022910a61fe8428885b0ff4216411180f6044204ac0790129025e03c8096812301e4048442b87fa10aa474c37f205901fe03b807e810701dc041408580ee021245fc4ad11f52276247917c911b2274446483f913a20fa451c9171145224648b88be906722444194467923e119a008c91f0021232e47488ca918323a4460484591d2211242dc90510b523c649289068187249406148df924a248a442c9251109077e49681de90bb24b442e4847925a211a46cc8df127522be48089389157243c4554835923a20d2402c91d100922b648e88fe90ff247446c46e1921a1b8243dc90b0dc1215e48486e08ca723c43294467915e119a41ac8ad08cd0b1e43f82c6900f21ec16341df90ae077a061c835018500464038010900b20140085059893601e482c51af8066107a89ac403226943be3f090ee972f0ba45cb507f889e41fa21dc405087510ce2028432a05f10148174ab985ca2ae2266c40709991076201841c8873101421c4435880a10d22fac4090be9106e201841a8847100c21144218806108220fc403083d46b63f290f4a083100c82051ab899e15fa46ec90111b946a6010821b0245469e2a491a58bbe0d2a8d1c4a508f9418e2a390628697) (ReplayFast.packedGroup 6 0x92c110409984e24794056801d0442461c80e86c9049501b62a3854908e601b41388099269a23e43bc883123a618a49a7409980da4d442a2854908ee0f8c3be823d03b61604054809902fa4d4c38c84e706ee032401b821b004d4d4e3be8581047a09c49a7821b26a54d9630e843aa6a715142a4847709c2032401b8026a6a309c42a4847b0442088c00e81e3208607048e9877d06f6160438c9062a05f1c6415e4f8584623e12632cf8f18c308ac7cc4c1ba6be36925fcd0630eea138c2c04acd857a0dda314c7750e2a16020fac3a1073a461a06fc4e320c501b62a1854903ea11ec23b806d0b021de43be877523a64d440cb80df01b6418c9a781e304c64d4a065c8110dc1025e2c69048810f4474471406d83ea15242a184e300da065c1d0839d269d01b60fa84e326ca13842b884cf0a86152423b847303321edc06580e101be036c83181e3205e009c03688030a3244cc0438029033200dc15e80b500d618a404b8377043231846258acd17620b8c5fc827d03ce184204bc22902c211ec23691d30496461c347824d0bee319460d809698cb112c20a889f26d220a4565c495012918a623d8628810f11ec04382bd0c5308941bd91d280db11dc06d80df20c6078c013847b0d9201b404383f704421abc2fa406d88ee036c06f906303c6009c36686c908e6038481785430a9244cc23d80b900da0af41fb852f0bea1f6c314936b06422b2c630c44b183711147614acb87ee3a7c56585fd1d2d2b2e6328acb18363184638858d26214dae2a491d3269d4d960e081f4812f4da404b9364a6d3350c9b08dee812f025c415881f114210540408d64812f011c24d8096a05f18748175355889611142288d2283eb4d542c084e303e94d9e24a84b6a6b344bc25b5357a6b24d5a9b2cec326c2359a9b1c2051a154d7e117822d1b3520c623d846d0d921a3a0fad35503b615242a383e3260e0fac1f4846d03ea1b249738241269e09ac126883096bf1bfc1a382b30eca20444944b3f8c6a2cfa418c5490a8e4c1c1d486c908da4b9c11480b908f611b4347858108e6083c418805116be10648b64b5f80a218342f5845710c520c615c847b08da1a3c2fb8581099e15242a184e116be20c49af840f211e22d44845361805e4444208535f9d4e0a0c8aa88b926bb123c25b48319062103c452908f22aa22d414184b71c8b12547184b5f888a112c418ce451fee3c645af8fe083eb4d540fa88310b014d6e2488e26a53f011c01d8d12a51700ec0314fed88f611b4046801704493f9623d906303c6092c1124f2983c6418a418c47b20c620c42fa4e5380b2218a702c451132b00ec974483189c20fda0fad3550b02076c2a4854707c64c1c9a7935b0a0a076c1d483e307d20fac2a48547260e4d5423d83d7269e07d4112822920c64d3c9ad86af049a16042a485430bd618742708519057226547028fe51ca620c48aa8283088a3f42729c4451ca538167858e051e520a0c94f905896bf05b45af4fe598622c8c0868b78932b15247f2899516d637ba7f2ce7526be39ca4cac543132a2d7c0b68b859d8e2dae225935c96bf2e145af832f16d5265603c85430a6612547f2922702da20ac5c28b83132a4a2a7f2cfed1fca4d7e222935d8bfa31b2829d22711ff414c47f535b8d761abc3fc535583b615242a383e3260e0fac23d84730ef215c43ba87e90fb21fb435e93550a5507d623b8021003a005c07281f4a6b34d645e3863d19414d6631f8639177d013e0278074a6af2ec4636863b18f14d562a2854308f611dc21780e301ba418c0f19353844a009c043824a9ca7405479492271ca510be27f842f0a614d461d0934f9e26418a9a6c5470a9211cc13880ad11f2474c052893691f3076c98388f8a697133c9a353498c96124c41a5347897619cc21e85f708414d160a19326a6870584275859ca68305842d7533f826214dc088533d903e4c7299dd0790acd4ce629a849108cd4cde2828434a66b208440f908f1166104425a84cf0b7216022c3c047085916062c0846d0b0d4ca640f8829265201fa999c02f25854cc63ca859aa2c7458c042442b808e10aa997c54f02f616ba996d12909714cae21f92b4a6530004048532788de11b4188932582464c8e0108224a6430104215531fa25e104298ec131263700bc03f53198026006c2a4814908fa048c10e808c8d330c4409146918d2211bc34c53178d5e4c560fc8624a62707bc1075311819e0b7407888371072428c85e84ef0dba0aca0fac02703ea0b52987c0cd034203d239dc73b0e7a11f2986c38f0f314c2e21f84b4a613100c23f847ca60f0e4c18f530583a20d841f853038e5a1e62980c6fd05c64bfe19d82b2a1431f541d186b321414bf637b92fb81e2435439052f98f7a4bde1c283c4a5eb1ab43d94c7587060f12637c36f057531ae06680f09767045c6bf4baf98d62ecc5d7862d175931ae637863b0c6a31aa637cc750c6231ba423c847106d4bce24884b32212165a978c38325df1f1c172872125db436c1e252eb916a12da974c495096e4aec04952e78caa1a52972c7390f6135f629a8d7ca5c7150c254847ca5c3418c3b6857ca5bf000403f52dd892612da96dd2bb20b14b662dd84b2a5af010481692d5915222c448352d3874a1ed2958c5dd25614b4623d8692a59f0514966c5490afd4b2e23d857ea593)))) (q (q (ReplayFast.packedGroup 6 0x210c03f8005248d4ef602b88b9277a240c23286a2a36b128c8da538389ee4e0a9f0c047205923264648568a7bf11e401352b9a57212ca9eec04302ce02429edc03b005612dc45988b1116a207c414881912760244030812702c24f6607381daa7af0e6425587b2a7ab00743058862a7a7014443153d18bd6188a9e7c8e1106602429e6c21f2797008409153c988a24f1e24a803b096e206e40d8062a78b11448b7c4b7103645ba848c447120e206c84853c384a2420c0414175818a05d408f53c185de0ada9dfc13920f941e683c8082a4e7172409b92c51216207c76188b3276e12ec9398ec6a77b129c45c88b1120621fc2cd859702c213ac050843b049a184c35453bb838602829dcc7930d514ede2dd93b5892212e221bc4b7086e12ea803c4930922401a968c46d25a14ece0198420a7630b7c15a51638eb2192c8b153af871222029d6c4ad00ae18744314449805a22cc45888b5114222a440c844908254eae24984b8a1030c4411143158aa60c54840442b893610aa9d4c655090a4b8c7b5847ca74f24c43cd535988964d643145217808e20a4454921701254e961da8286a74714dc0968110a37700c424191baa74304e42df853521914e7e016844d08214d060178410a50714d443f88290b7e48fc0b48039250510ae4548829008e10ac04884eb26814e76242847b0cf616129cdc04108594e661178080a357049c8d55397a0ba4c029cad0890835476e2b491db11ad4e4e202845311f54e461ec82aca71f1dec348533ba676020a958c54309b7121495844d589b61b7426a538d85ba03c2161c0d1209103de2ae86fd09b503be07b82c301dd4e2e3968796a5830b7c390524180564b0202cc05924814e26241841ca59b0524966406f80de0bec0835387922e20729c2c48f246d4bae01d849500c2206497553838a86128c2d6536d889a00ec24a881d104220a440c80930122018c9b680cd071a079c17390b6a70300d421152c1807612549608060a6ff4aec25c537da06a149a9bdc4bd09ad4de63bf8e9ea34710148d15377903e4dd645984baa0bf179c82f537182524c6a9a8c057094e10d29a7c2f707e142068408122a69b114c20d515f889a12d2881c2f722060fc280ec49517a53f9614f83f2983700cc2114bdf893610aa5ecc02f00fe2f5640f88b317a7112c25b4bcf892a12d25e6c16d127120c623f841a8aeb1bdc39045738b4615c61d287b2820738842fe8e2881f7121c0a9808c81f30bac06688a281af15d460d40d381a62f7c5e9832317b1034e0698bd5065e2f3a069c32906762f32036c58f2485019e069877d0eea035c03387790a8e152423d824b1e5201b206bc54908f611cc13186cd269e4114361406da6ea0882033c0af01a61dd43be857100da4d442a285470a92150c23d847300ce0c7c82282d104de1b1c831861d09fe116c293406781a61dd49a88067269e09ac06b86bb0d5e03ec40040d781a61dd43bc806d08f603e2069c06703a64d449a6857301a615242a38103205e035c80e900309c64d3a06bc3e301ad034e9a6806d26a211ec06983e310061ff436486ad09c603e683183f70be9034e081934d26a201b403385470a9240747f288310e2a4d3c79480f9260e00dc0694fe5a6a215242a3901d1fca24dc135806726e203ee07d91648207040c03340d7847a0dea036c4e1269a414c033846d0ef21dd40368035084618240f185eb01a6457c2a4847b08e64d3c82286c681a711dc06b80d3004d457e081930680db1dd43bc90530a8e152423d846d08e6457c0368422a2bf1dd43bc85470a9211ec239801726ea4d3c110904522bd4dd6131826f04960c7c112406d8c12078c2f593750d7a1b04822806ca6eb1b343ea824b0d8e0894137831ea6e71dd430453719006400c3648936a6df44bc25a536d889a00b4030536b805e02029b4c49501254d4e0408491246d4d46391806705fe152423d847301f614748319053260e3c4c82286c30fca4d3603381c70b014c1e135826f05a9414e0a888f98efa1602418c779106115d61178c6481f309ac13780f880db0894131824a80cf414c13b88f900ce11b423d85490a8e01b40a8814f0aea15cc983824b269a24dc110901d002e1c24211534d84de0c7c112801708461c240e69002a60f09dc391901d126e400c1f483f7056e1c6a97ec8b1096d415645884b8a0a7019c3919052922f4154414849f122d48de40f91f5916612da829d05311f2019c2a4854700da05440a785750ae61c6c7f2901d126e400c1f482b6a0a701b42ba80670e123f94749501da08a4c1c3fe4fe587d61b3440148f980ce01b42ba86c910621c240e688028c5317f4225841282fb1b24973409985d64bf2033c47308f615240368151029e02640be934f04c63ca43148225045215d40a781271abe20c403385450a8e23e49368ea691f317dc7f240679062019c2fb85450a8e49b47f28e2080cf20c447c901d093e1b24126854908f611cc0418825103a207c8aa882911664164049803900ce12dc35d843d10c63be280ec5f70a8a151c2a4854324da3f9478e48f99062093447c85f70a8a151c2a1926d1d8e3f9622584e691f3489c829882b000a47d2314c17d269e098c036814f02a23f92273c02f246d086e06e802682fb11ec2a4854700da05440a78575208a0c7c98387ff04de1b24366906303c6) (ReplayFast.packedGroup 6 0x54ce27b843aaa6308b43ac952f8c9619d28bcc22d0eb204e48bc46b78d6e4b8aa96c48f26b154aea8880beaa5300b49ac5527805a124c9ac490589ee10ec1028613120954968e488b28893112448355238f261b1aa90c5372691547e89d8676818b0314013551d8b923f4a1b5c2ef06d60ada8a8c4b722a20a02a8dc6171dc954660258e56972709fc13d8b92aa2f035416a5515830e364aa89c16520f949260ff9248aa23028c6af550f8b521ff28bec16122f941f6095907c84e709cc48f550d91624ed27afc22d1ebd542e29b950aa45b121c0a9823d2459542e0968566a9fb53f42ee87690eea43dc96653fd890e4ff2a84c07b0a6e4fa4a83d349116154160b2853d0b3123de11e8311028e4c9c7f688f70119540e4428806aa030524a7fc549024153f6243814929f7177406f54f986220de2a7bc39707d92f8e5f3850117c55276243949ca9eb037c2bf878320c5037e2c180df0b0153ce1dc81b0a16311cc23485850a26160a41ec83d216239da5edc18717b6410aa78c46d08f61a52a77c177024153b6a76812f02763cbaa76cf1702623fca9cec4850d224e7434b54eb9d1604ec7424f5d9eba04ec7bc510b825e3352042c08522161042a74c4930922408aa73c493091e34c26a0c5bb0b8e3502a72c2450f0a1a42a71c02f254b4a9425b4cfd99fa171c67a52078cb6481aa70c5a30b5214aa7c0c5bb0b8e3e02a6fc2452815484e2429212a9bb04dc07f54db890a1a3c23d857ca94311a4a5054d9891e535e02084489c7b1b3c25582670caa38f2a4dd49b289d535632d82610445534e2b4856d08be103425a54d18cb6098484054cf89263a82773cf4102623b9aa66c5c30b9a4092a65c43f26b9532632d868ea98f05843c9859aa98b093414251fd8aa647f28ecc22523b208829dac5c32769530e89784baa907196ca4154c180420472a5fc46d08f61a5aa5ec43d11f552ee45993b6a973170c248932ca96f4cb403f54b589560282a59c6e30dd21832a58c0db099952be07082d4a437196c90d8224a95b12143c2815108b9466e24e919aa95700bc484843f293552a6209912f25b1529e3a58690a94b4ccca51d12927d11a7e230869ea2c708c48b151d788f6475a007c07b001d50de8769436a86b1c14a1a475d8df61d7248ec495123942d60cf90b4a633121c98c532b891e4caa635c2dd18d54bc637992f0a5af114496b51b3825a46ca35bc4a30d6d426603b90989f0b08bc7c24c61845e3182033c5e100cd4c161769304a8df08fca3746c5872e1b12a11c3852845161e24d8586a82b0e2ca0a53b18df24ec29b2c4a526c9414e2f09052a71300d49c4538189064e022fac6630be940be178902e98df1c4c63754a188ea1a52a4fd49b096d502e242940aa93b15248d1549ba25e104aa4cc4a3080a4952a4bc2290bee1a5aa4ac549028a160aa49c39504e952463c29470a91f12549ac548d8896104c89792dca91712143c294898cb61a52a43c44b25b9521629a8598a9070c44991811c8d3f14d42dd869f276e5206884859aa8ff1c5c30348fb880a23eaa3ec263210143c687886bca8f717ac81b5479849a4202a34c5c709714d0640f9468a3574d048d5931a921b0fec48645b5806a16d2a3bc455235d51d6283916ca8e7151c936539b891e111c9cd525d8a864972a38c54902961612a37c65b061a088a93ec04724f951b607e8074a8d74fa48949400a8d322cc9b351378e2644daa33c02504415196251847ca8c709344915461890a15faa2fc56f08f94b6624892d8a4b7196c92d514589ee4512a2ec03b247d380e2038e02a8b708bc4045459889e4a4e102929320fd515e003800d00c5515602b9392a4e3100c23e811324e1514e2d187b0a8a315240a291a4a89f170c25d544d8cb60882a25c49f2505512601984550839498623f9260a59b121c96651d38236474aa23c2290441511601a84e127114f3e0b4849f0b7e14d49e7544389ee14a2a20c495256950fe24f8090a87b05248a18790a5274a4c45352538a6a494a9a7c44520591b160de934e8d7f1b1423a86bea87718342408608a87313e42d754378f6621e41cc83789af31cc43af47038e060aca6b9cd731af150d62af937a85771c6415d475d867e19bc3ae543385d615d2a18c0e1032d42d606682e3216a31d2a17c0cf01e150b644190a4a857220c43754299cde04c46b054278dfe0aca960c6f9258150961d187b2a8471ef4a10c72d0f35507e390875f11be244a977c6f325dd50768b587fca83717dc2678416a8331df42c15417907603baa0ac7350f35504e17790aca82317dc273404380860114451540f872e0fc215cc2f30e1a0ae290bc49b242d5036367877b0d29502e3c28694a1cb0be43ee90e4a81307e413a54078e12446a9e7d3cf0b3120ce41988e083e707cc107540586ca0fcaa01c3b70eaa1f3aa00c13701054b6e96d89089fcf0a0417082829b8b3f9c1158dc4a7ff08f407d53fd829202329fdc22b0276020a9e2c495007608149e246998a921a629fcc43b0a06218a9fbc7830ddd45262a4814b22914fd682285b0a7e713ec31082d4a38746c412891c2a5fb20a497e4bcd893e2f329f8c49527d5363e2028d8ea7df14f42e08598a7db20a445893eb88a212da9f4c5c909714f9e23c86c690370104223881b120d4f9617882b6a7c7124425c88b3103e)) (q (ReplayFast.packedGroup 6 0x202709d5ab1c2604d471f510b98f231cc31a8bb09e2b442c66e4ef1aa8e3c5409a8ef0a5374a6c09155b79d1e04d475e55b589ba13327f8c8091d3d1a9e0b186a727453d6e7ad813502763dda7adcf5b026e3fc2085c10b002156769a2959d0d2520160ee8804a73b17dc267939ca617123c9855411890a1a44a7894110b0542560179094ab6709340ff8d40a79b0c449e6559d8cb65672ad8c131122d465e8cb91d8ab5f09144ca55a185ce00ec491809103ce56826a0c1d9055934ee6a08d350b8234eaad6c23b0d29565e2fb9596ab5704dc09d8e0cab5320fc0784d7d8eaa35f2a21c5d92885569e122938eab4b11ec2c255a38926398aad0c0cd071a42daacfc1e1044d50460939410ab3b0c4434a87812435566e2fb9206a9a7097ca3754c3a986104aa53d4a729a5425684a9206ab33173469d485d81e220dc42e8256ab2f121490355958f0a121434b5593a5b2389aac1c24d03fe0ab2ab6c82912454cc63ca8bcaa473128429e816d266126563c2939c901320244ca80ab046248e4017948f1c3d4d0609a8deca47320244ca80ab2b0648e4ab08de904524d0409381291cda15248a4831102c2048c010821f049a55b29a0c02f268201faac8d4412b1f44a4999469982961a629e5c3112102087c23d93caaac304dc74d499599b2265440452118f46080e1318202a12b484445949958462265474a95612b0608a484a95912b1e17f4840831109ce11ec0938120a12b08a484a9081062211ec10f85fd0042139c0938122ab2344c400e9042a12b5584ac18229005e563c89881e10bfa104c273949b211e04a409b88b51dfa3becaa1924b1e060f64366877d0ba64252ac7c02f0bfa104c273908f025222d496e8f00932b09344ca82610cce00bc205810304c652347155583ab063a02ac6c261123d35fe6bf9130ab1744743cd52119142484291dc495116622c445a881f1052206449d8939033648eaac4c54f0bae4682ac3c0d5020d56160988e6c9aff099c8c388bf046e1d146bf5583815a5582ac0c5c1096521de0bd91a086f30de443b8372aaff127c41a557d8ea254baabdc61d0be955e611b9130aa3f547c412553baa762092abbc05108711e0e3b8878320c61bbc26e84f5233e133400d8434aaeb192c33855738a6a1592ab8c2311c3d541ea8392dcaadf177caa8556d892a4d9c95d8094aad711942b25569892a4a92828d0510ced559e0bd8143062241ea828c02f20a1559625288030ffe1c9c3d293f380b210d49f98862aac7016447d5561805e523c6f4555f805e523aaaec4cf20a5556e8fe8124a63f4c7c25b51638276458aaacc16103b546ae40f88a1235552c607094b090a710148d186c325c6151c42950f789c643daaabc05708690216017857d0b06133c09380849e2715240a585829a5b089c7898d2caaab44a449d555382524ab2aa5c49325492f6e2a78bdaaa8f04bc0948f5aa9ff0514a7f553fa4b223f41a693988a77194429d8834aa5b04a492348ed889623b2307c70f0c1d021e3cd80870b9d420e8419398a98b124ca6248ed91da551caaa8eaf2a9654b4aa984931f2154b601784ad2a5a3e2483f9359211e124445a84bb0b7254fc7c6554baa96551c67f555591da552c03e80beaaa723b4aa395491d5d54fe02b953eaaa305442c0553f830613dca9f9510aa9f0bb416a554b815223b4aa595471d5e49fc01785fd1f1a526c79c554d892240a2aa5c8ed2a8e3abca968f88aa9300bc9ac552d805e54b2aa3c8ed28b63a7aaa1c5cd09752f565ea8080a70b4e1404049018baa150c480553ba2764962a88c4ab03060282a62c64b0d494bee275890582c25212476c905014a23b2949c5fd239308b4a6248ed889623b46b051458b8e12ea732c271123d23b6a88802d1ada23b401c929291db2414a8891451ada00b4aa1848d0926123c24888ed1bbe374427b953a91db124423081992392205c45988ed097639942e3802d20fe17f410288a50c8e018c032913b05d600f4338875725f5551640780f09ccb39946ea5543aa2254a46b6552b8eb204cc2b45145aa2224146b69529091e54ac8a28d9eaa83411449b4e6589563992a9fc43b0d7616c2a9ec17723095446a888caeaa5712446d1551181522412a6cc86b0ced53163ac8676a1c7438c403529d87321eca482d511089654aca6294cf12093c3647b8f0c920b4a74482952919b55316482929d298a5364a9484911d595496459913ca9b3531494e890529b23ce402b802d2a7a17f4209908f116a44f47c554d9aa52123c75454c5920a33fa94ec9051d5d3e66310843a920b2414740490789224d62482ccd9253a3e644838057094e5494a27913d120a3eca483ccd9253a5314483913d1f51531666c929d2a4a3e667cc913d1f693e66a6c802d1f6a172410288b5103222e48aa806500c6002c7cc8161033e53127ccc8bb0bb622cc42193bf27463e6447b8efea98f12b413888bf298e028294eccd91d3e54fc483944f096e12ec2e6929d1d3a015c2468904a53b121c7d580c11f62054c94e553f99b2549474f54d9a9b23eb2a9ec4870d6d4a763be929c8a7f14fc73b53a5845a4e92a9dc5fd040a23be21d861311dd54e627595048d6f101435b54c5a98a247aa9bc1a515ed548603d952099ef16ec67b529d8a864a72a9ac3bf0f2a1f3aa99c0572a6521ee25e887b26f5) (q (ReplayFast.packedGroup 6 0xcc22a805100e95a561028d009d7304dc75c566b8f2659aab32c7c12cc9126624284989af30cbc6bc562f85c658baa41c23f29053e062e48f80a633007c98c420b8942082ab18c2f92c6158b6382962c8e6b0e2c39a563b891258eaadac5512b695a4e0178e96ab4f1b3cad34901830a2402a3ec66128f9381e03d8e06a77b12749de527788f649da9e7c74108f94b7e2278ff0a5074a0c9e7881d25bd5a4622892d8ad1f00d4930568d82c65a2e24a803b23a2457ab44c58f1d755a1e24f8079105220d4006923ea68f4cec412881f099e44ec4599346a96b09c40c394b4a70b00bc21f9384a36f51dc9d98469236d5916459964511615a16018922aad07058c5725525903e5492b40c0a711d959fe24a9528acfb207c4599486acf71bb430450f18d7a43c47b55679824e15b2b3bc3bf1d8159d623a868ea9af137c20e528189424a0280dc44f2035110e22194d6a8fb08dca3e5673892a4d6400092e89f5b08bc7d656718d660e8c3d74c659f0a3192b37c22f1f6959ae65396692cd559b61d08274acd31f04b34566b8f72316ab34c7c71955599e1d094aeaccb1ee43df8c5486f30b241e7839b06f1598e1178f86acc317f46d2565f8bee565235cc6b903f257d2a6ed4dd026e49ac46b8001069a4b0ab2ec23d0b6912663bc849890831de442045678b7614d42b39077116e4edab2dc4ff0a5559662fb9380acaf4e042da868b0b095956a788582aca70144b28c5eb10c5198e01991af083a1c54331564f89521b1c36087a30db159362f591dcac9723b405c56258cb211d402894492c4a130c21a51eb8806004c8f554658a9e1014a325649849203eab23d4b30d1d591642188290d4d590e32d86638cc61822b20d39300264982b1fc6cb242312a4908528f8a96153423d84a90f461b240be86930d7a1dcc947563d8b924fa445988d1224e45e2b1dc2490ef605f2b1cd477237a5122b1bc131127552d602594b48be707dc2f98626ac6b058c9445633856604f44228874ac631fcc394562f833e31d2b16c2dd056958ae7c3962984563e4ab13c12f1bc94cde28c9336a38320a48e044498082123c2268448ac4b49b4a3b52e3880611fc97147358e6a0c1ab11c4850ef205f2b10c13100fd0376223848f258d032626580dd0191587e2ee9418a87f00eca1f52d5a5aa4e6ab0ec39907261d22b0dc057094e218ab0cc495124555463c29550ac2f1134b0ad2dd257646c280ec081103e22cc80e56138caa1214971522585ba4892b08c0ab11d9583e31e9568a66b22cc458881f105224728cad2e9000255a258fd19520852b2601784e70102049c99a481b840a206a54cca990342066c58f4a999592067454c560d86760ca4607560b905222c4484456b88ca15aab04c5c92755581e015845125494ca645993291161581621f8ff0ac071254aff5601892a058c49c88292bff22c49f455fd91624eaaafdc74b0ad157e62429204abb704a4a5c893aabab099c25686550d961b026bcc6ff1af1555e1249140a94702240af537388963492004c009001a4d22939c1392ba906be0d795df1d3117c6a5192c4835f49cc02b93930be249cc0558453195e33942e193b526e614d46719261005206ba9b9c057094e218c309955709d6124c45c88b1120621fc8bed4c522fa16622f8c05724e64e4c2f848318532247a2f8d27300ae129c249866708a6555c43184eb0c26576c6b585c3276a4ef43ca88b9116235c4481887f298a093448f81610b3252142998d69261211fc27085dd0be220c49b9857cabb7129c229869b015600ac9ea81af2bf24eac459881f258a24ec09a883d2bb63ae20d7c4a708a6555c27d805710c6199c34d847f09c206bc41880e7210e42242f58609059e247c384870f032214c42a485b90b0a4eac09392acabf317242e18ed8835f015c253845310c6184caab84fb0cce1a6c23f84e11062421c84485eb0c120b2c167891f0e121c3c08381910a6215242dc8585024e4eac45c88bb0bb6240c0d7917d298957de2c185010b0957d62f88624a4e702ac9398cdf015632bcaf9c44b101149ce24995df2a4e3b0c6b2840500ae00ac939845125ba3b1495288b30462207c75a893b2bda21c2af8c81f11664faaaf7c44f101157b61308237279956d627a95b4abd700acaa55521aa4222c2af4c73f0f15579e2398584915f22bc45b55e5a67222cc96c55b5818e56d2af1d1dd083944663679118abc31d2c2b654db8bba1de424294db25921a3a789c4851e25577e05595dda5ae3362a39c54528e5136e27084daa2331de43484421883610842379118abb7098411b8311043d576632d920ca4ab12ac92a54d1848a5342aebc7512ae957563ac856ca79b15240a593cca1271c4c15f43b38766424aa6ac23b29a9554eaa993b4aba746647d455d18b9a12e29aec8b325b9486623a8469243140b69ae92af2059573e1188f92ab9b21ac92c55cb84c24802ae4c4650b35571e2e485bb1b25571624984911bbd570ea0983748caf1a5434886570c193b9e09b8ee6a1e71b9c87955c18bbe3262738ce71025e04ec73b55bf825239eaadec785090a56f29cec02f103e228403f84130822049c9ce524d890a4932aded4710a263c4aac7c0e108754caeac7932a9e271e1478953f78ee24fdaa66c5c9299956ee74481291ce956e611b8220ab570cec5815547a65a) (ReplayFast.packedGroup 6 0x2f22e9c5d32db15c5e2dd8bb8a38708148e1571380b6188443148f591ea12caa2dc241289947c6225945a90db17dc8f8400984a223cc47e913b001222b443688b904160a0c3e193aaaa7f17dca9f52fd889a4bf2abfc6550d96537aa31d46327954dbe9b7907ea8bf01e4abf52e587064174b8940878aba06843dd8086a1ab03c486a92c08aef15dca2f47d38fa64b92a0fc2eb0de6507a462c6f7058623143904c6b85ca1bdc0cf8c6b21860aca976c7cb25d95c5617c8728aa6f0e647b5406980d202fa44dc1a90ac2226c97c52ed85ca06a49768574956754dc55955178742545ab89c6ff25fd5c46b1690c327191b7e2a685ac8db71b6c36f84d6ae1f033c07a54a3839e528a499c59507220b0ca1088cb12655c361718839112a413c07642f3822e026c0c7421b8e1a0bcc15e40e381c6086ab85c0cd03424e32b84c0cf01e5431606784bd09e24314079570786ba4a52b82c6fd056621d440888c11252135c36f875eae075b6c8768694ae03114496e56ff892651a2b2cc4cf2cb1595612481530f0a5952b7ec4950926355a89ac4cf2269555630994c4aa7720a45e651678bae459a9d3d55527d54716229961a8e6754ec8bd44a184a212848e24043889a4f1a004c49311e622b447e886d10520944105906b012a0a0c7f383850012164c0218733274d5bee24a9606adf318cc53856f780564a92b7ac86b09715bce2d483a501c21ec437584feade30e340668812addf11349754f4f9e9e16ec7a65111880610243064417805e444420b56ed880e100c235858309d15a0eb218222acdf1d2470146578cae0fda8e7c2a7239e0fd2af3d10b281542b61ca829507e9356e1ca829707e92f161c3830685e32f1417890ac90970e643ee83f4907b20f46ad8d68909303442c7817110962124182888509de1b7c59d55a5825a5a0a9f2ce87025a39ca6adcd5d025a356a81cc7f70db12f1617881d300de2f149f2835f069e0af438695a5207218e2ad2c21f19e6182c31c554f817e584405d54e3acc63e8a9f3d1411f1532063378eda978b0bc40e98bc4964f32045935141acde3682890c03101f53d86018914080d302ec03480a09eab3b7c0988d70967b11ac23c8696884712042114b2b889a538a593cb3d164e157459540878e5a16441c8808696770e248904b378b220e44a10484f909e173a57cc971004d25a64b4802695eb2bcc57c8b3a95e72cdc579862d15e92cde31a863b166d3c6e23893e6969b1f143dd8b4c99231254b1e4c8588d2579a5decbbd1d793206640855f0ac23212640cc810ac63242775cf551dd63d840958f1a9eab3f8c787812d1ea93bae09c81331dd54f7e752813b026635da796cf2d1d752d3e76085c11d752cd61cb819096671efc5a74b3196622ccc3dc8b3484bb09740f093df044d3e6602d84a51f313bc623584770afd2ef67788bbc975f39c45d78d62a21711bcad242c38b2a0b0a652d577086a12943054b3f994a442c319863f17852bde5a28b3f15ed2c5658a8633162d4a6e201867f0c0d40e61ca81f92a9d32968858ca50c6e2f1a08ec11d0319327e1788106978b01c40834bc1a07229fa5decd83025636525d7ce711ab604cc6b44639975e2ef4317863d0c722f125decbbd0c6618dc5e04bbd977a18fc64f4b4182523bd257ccb410c622be208ed29b02395bae23c96bd804a089a81cc63b13693286b5e903919415ba62b18561148531ce6398bc30c5e2ec2639c6310c7a31cab73c44b2b215b9621d845a9b8b3714116822f1b6d07c60f8822b04623f620f8cdb1045a37720f6c1f103d959b60f7809b2cd9217e442885eadc7111448492af17bd48ee015923aadc30004b5056a98b4a1af232fc433086a17ac0fd86ef210e154c32f91a2a33b00d4243919caccf5aa4b4d5283893e4a0a9a7c047088a599c9a75525aa4a4cca910c02d244245ea8e3c017238d580e24a8163012220a4b0156df82d24a0235fc8790d7d5b761318cf283db07b401356db8e821eb2b6cc4850a861de49588583099e049c48651eb89464e4c22991eb00b657d48da56d7824e48aab6ac1ef04e941ce2569072ada71784b68c7790b014aae2e492ab25695b3ea9d8082ad9b1e9c1d085b2a59711bc96556cb90f20e940c781951ed6036c09156c98cb6088ab63c74723b15b167c582051a0d4276371909c98ab30841918c548ddb1bb43748554ad87102cb5d56c181aa5afe2d18190ad7b5af45df862d17855af631d863519395aee7a285fd1e795ae616782c9041951660169458ad6f4a3496856b5892a5914a2056b38b922324a205181891e4602985d28925764c2a6c7c4a31b1d10de40f88b3086d5ac632a84a924195abe2e49192ad5b049c2da56ab89025122b54c00126b157f69a495fc8e6b220c39a5667a55e4d9a43bc5d90a9e21daae6d5cd2755497624a918180ee46028f3c4e324b916be2d785b10a9a59c23b2c1ef2ccd1d863b086db0ec90f2e1d191e6878f0e2485242c187960b041e350bf8fb659c2589c2d9217e4bda199c33306560d141a18b1c86670ccc585834918250cce1998331162530061a2833318015a9e18e8d2cacd71f045e35669864a0cfc19b8c12994f59ac653966918b95a96a3d9576ad4748fc41488b1087a513ab50d44f257648fab4fc0352d3b48ac0a780bcad3748fc95d93b4ad33015ca8880bead2f))))) (q (q (q (ReplayFast.packedGroup 6 0xd4450387432ee204fe3a0874305561f8494e85ab0d0d01ae3c4836706ca0d4419082ab07321f84bb681f700d604fc6088b6d1636311c16e819b019a509c4378875101e03b402e85e70dd21d0c3a0870317ee2fc462086ad25ea5dec16581fb0daa448ca88824901711c0e3c487e105561acc30dc23f0da9179eb3887af17ee1ab45f88c40827f01ac15583990fc21e241b3836506a20c84bb6822905f2448c0cc81d9152e2abc37886e30e161c243d896710f5e162434d813f019a179c5858c131812302c60285612486301c287862f1805179e066878906a20c8430d82ab05f2448c0cc878906a2179a30dc2dd17e60acc0f58b068bcf0c84318862f15462c74381413f8e121bc45ad8b6515c22dbc5b38b5705ba15842f382b303d621bc43a88eb101e211430d80ef254e04fa557c7e12e291c0e16e8703185d2a8e16e8ba10e07432c3814a978fc20e64b8a86f10dc61ebc3568c39181a2da416e82b321865c2a035c1f705560e643f0875f0f120d44562806b15861ab4b8f81ed8dc65c52035c7e10f120d4415583990ebe07dc56282f922460764560976d156e2a8c1b28a9706ce2b1c37f8561157a2aec035858907ce1b8c88d8637155d01ae3c4835105560e643f0875f2eda2adc55181f7158a0d9454b8367158e1bfc17c912303b22b042b08abd157e2aec5638a97158215844a385811db214a483d84f901920b5431b8aaf03da01ac1084abf8e1658c255ec50f0a322afc55e80d100d907de15583990fc21d7c3c4836706ca0d44bb681f70f6259c43d785890d5a2c5c0cc81d915de2b0c3198abb163a5dda577c32105d62bbc58e8b15109e03345b4863316c5213e175977d1826302437987c50ac2213c3904b1787321f84155875f03ee1ebc35696710f120d44190976d07ea0b5c17a8b1715df2bbc37c82b310de2e945d18b51171e2fc60f596f0974b1be4159886f0c6a2da45fa81e72de12c5e3568b948ebf074c83041f78f120d4415583990fc25db40fb82df05d62ada0fbc7410e861ba43c4836506a20c8415583990fc25db40fb81d907ea0b2c17a977b0ebe2c5c5cacaaf0c6a2b0a58bcb1716a218d45b44b1783360334bbe8aef972a18d4606475f95de2c5a0fbc7410e861cac374878906ce0d941a8832105560e643f0976d03ee0fd416582f52ef61d7c5d28a97162e2b840d09182974b2fc45518ac3033a2e925f8c1a7283d1d7e15583990fc21e241a887410dd21d0c0fb83f505965dec17a9775187107de3c4832106a20d941b382ab07321f84bb6819903ee1d7c6048b652efe2b0258ec07304211d7e0cc83210ebe2c2c58e8a9715c21f149608919101e4c3c02e82108ebf1caca0f8ab7158e1be43e285610ebe249c48a92c083ef06643a087430dd21e241b3836506a20c8415583990fc25db48c181f7187230245b28ac12ef61be40f281f905662fc4583d6f110dd07de0cc87410e861cac37486e30dd60c84583941f15865dec0fc81f71a59507ea0f8b6f18265dfe066977d8df243f2583c7410e861ba45858b1d152e2c5c57087c52ef64b040f281f9160e24428c1c72b0e3a1e241b3836506a20c8415583990fc25db48c19775174a2bbe31a8aee974b2e94bbbc635155d2e960668ba51826507e3e28561283d5dd63c483510c6a2e7a8c1d77716a12e9686a87c50c6a2e92877c0cd2e5d1e2615583990fc243bc8898fe50382460c36b87430d661ac4bba8788aef71ab497a862b080a128c343c47d0d0e1b52583d6f1160d5dde31a8b6ca1df0aac1cc87e121de444c7f281c121ca5ddc3d891832ce21ebcbba868508ba41ec34086ad04825de65d78af4aeef0aac3f086d8aeeb022c3438936aee750b443751838e8a21e482287af2306153c01197718d565dbe34386d8aedb0bb41af83eeaed71bfc1a39632aed307e416a54f7a23e53dabb3c6bd03f21b0a618cc4b18f60ca461857658272358abb1c48108395d862f986270812009ab22c4952c8a12e2b7ac32f15f5449629491250a5d472e2e396f523955d7e3a59488aa2f07bca8b575d847e1a528acc64b22b15d6e2a38584aa8f1254aa35759992a325c3e38c52aeaf1384ab754198bc25062baac4570c3a4f4aba9c2292db95d4635687fca65b4cb49cc574f9052192c41a800d20d553d606f94f509ba4fdaa5fc65b047e502aa39d473297d5d360338582ae9717047915749916608a49ce57478d964b9aba2c2cd0592065217dc2fb05fa14baba1c67d0d1211f2af3c7852bcd05f63bd823f02f95ac694696b0ae830e4c1ca8226ae7f11e423580250442089414a839506a60fcc1f68773059605f413a573dae721a52b9dc02d293d1dce3b387731c055ce63b787811c055cde23286708b7b14d43a885bc83c30784134944cae6b090432d84ad04e25134111801d004a02848e99720ae67051c12185b4ae63121c0465065a0ca0882b97c389061205c4b96c84d11155cae1cb8194ae530e0497751d18286520a370c79523361aa423286130b2e13acabb45e98df61cbc2f486e091fb00048e848f3845e496447988fd10520d34835800127315c9e2cd824d0f261b0a816c4452059486611d921920e95c961389698ae47465c34a560bac164a22b90c65b091211f2b8fc7dd0f5d5c763988b3a91ff23fc5e653c9840a4f22b8dd0892c355c66110822303c60c4c8ee56d991da) (ReplayFast.packedGroup 6 0x22f61938339181d219e3848606909f278c3e389e090931bcc9778721058a435a062c0c51d725d946dd40c5a9d6362a026c04d01891d8619c82b310ea42f44078895209e03c236dc0cd0706204a26cc4bd2e1222f426c46c58de61f1439045a5872a0a3c1fa452985ba1bfc1a390fc892f0d840c9445d8fd25c52036c06d2c6231f207bc0cf271901b63868c1d0e16317c3838c7f0dc61c8c392806d159e117462680f706420cbc1a38c33164a0e4c5d983f116f60664433971088bb1c3460e806d159e0b743858c5f0e461c24638870718fe23ac19d930110de21d440890a31182125c2858c690aba1f24b82406d8e16317c22e8b7b0e0e31fc2918c690aba144463186f110ce01b222ec7230e4a1c3460e870b18be1bc429485a5189a0e5c0de86c507ea0c8415982db08b916963858c5f0a521c1c63f870d183a1bc416c92fe8a5303542888c63097a1c1c63f852318d21574392870918e21c3460e86f110de21d44088883118224a4a1a84d3164a16942948bfb2ed2545c63b8631176d1696391870d183a1c1c63f8397073a313461988491af114a6391870918e21c3460e870718fe14a4626833b109217f43b045298d8a0c841a985a481ef213c5fd870d183a1c246388c7f0dfa2b3c16e82b310de21d440890a3101e2304494893d092e142c634855d01ee1b6c2fe8762892f2b3c37e84cf147628f46318529097a033c82484f126f616e42f484970a6a483c2cd493da1461c3460e82dd0dca2fc4b858c7718d2142c63190ff2de210940f2862691d7433460e82dd10ce0e0c0cf88eb18be1c2c28a8505223631a46318bb70b1e24f463f833b0f9258bc85a88970402228a49ed31106420ce41918b25186615ecaf448eba19a5c4460e4867819a0344567851118c5213e17c97150dca1c244278bb7051e4c4a427cc710c6231f498b8c7690930bfc29190b318d21f2463f48478372026c05d48078fd643823c4c08901751ac606797108d57045c1ce97068b4b429c619429b85ea0a6c1f6445d854a2eda1e3d4070d210e1e384963083f713842c040ed88b245b2045d237010501ae1cc8789027e0f6c08784730fc254dc2d287430f5e1ab4381808b2ce216241b2836708da11742a781d9033201ac155875f06425db411486b100ba02bc0fd80ed070e2aa45568aab154e15847678d69084e4e1455284591d890e1e0868e77070e2b442b08ad2870f04341c480d10bce1cc44248ad881db03b41e386ab021a2d545b0838701de50b441b46ab9cee171c73f43c796ba308408680cd0d5503b607683c7070e4c445be977303ed0f1e9888b5881db0b741c4810d019a05c442380ec83f70e643f0810f0e8659c4a9b85890b4a04fc0cc82ab0ebe1e241b283212eda07ec5828a9326222c220fdc3990fc2043c3a187af0d5a04fc0ec808b00d60aac3af878906ce0d94190976d078e2b9c5878b43165a2a7416e873103f6219a1e3c06b070e1e241b287e1021e54dc2d28399027e07640cc808b05561d7c1b383212eda07ac403884f15422a6c06883c705560e643f0875f0f120d94bb68a95021e54dc2d2813f03b20b6c49e8a90909f213c58688eb05ce2bb449ecb1d224923ae5f88867906e4c3a427c0cd05ba2fc4911480795c62a3c56f80cf24491ac63c4813f07b6043c3f08743011659c435882ab047a02e2381c05908751be63859714878f201c44283c68dab0b1c46584f28d631f841cc80530d624f5a355c7312e5d179e086972e80a7014c050410f84520aac1cc87e12eda1e24190835106ca0d9c035808b027e043cbb882ab0fc21b5a0fdc387250907de16e9426821f04840ec82ab07321f843af83a908d6160c0fb929d0f5e1b8c39596ed021e263c4b78a69021a5ba473b410f8b1211ac2c183f9024206640fd96eb049a179c2af90df1336250c49e89830dfe0b74a138edd1cee3aac408810f050624a443393490ec5179e4c5894d0b57043487741fb928225744b1897b05ba5c2c861942683ef11ac2388f6e827f1e2411e82ab0fc2022c3c480bb0c361acc58f408b8f120d941a887e107320aac0e083f5059a04fc0fb811d2e56008c2d386ab011602ea0fbc13f0d6607041cc82ab0fc20fd417a82cd0f120d9c1b2835103ee1ec42d385a317b607ecbb786ad0d56160c20185a912e618d44af45a9907a0924b4093e51d8907ee1cc87e105565db43c4835106ca1d7c0e083f5059a04fc0fb87b10b52168c2d3858905f20c842d586ab13ea255c4bc8a6703f6295a2d5c7e105565dba0fbc6b30e861ea436a413f83820e6415587e107ea0be43af878906ce0d9494e87af0ae604fc2d385a90dc65bb4295406b8fc20e64155806b03820fd416581f70d66026c13a41f783ee01ac0e0839905561f841fa82f505ae0b343af878906ce0d941a883212eda16ac3a185e7253a1b560c881230d0f00848c345e785560e643f0806b03820fd416586e90e861d04bbd81f705ea1e241a887a9027e268431a8a028b571ec43d785a70b4616a43568b950b1216ac5858c09180e069c067884e8b571ab42d585e7034e2e7c31a8c388bcf2594bb845ab8d5a1be41598875101e50bc5ce8635186907de1cc82ab0fc201ac0e083f505f21d7c3c4836506a20c84bb68c11158a2c6c0fb87b10b12168c2d48c3d186e07ee0d3931083ef1e241cc82ab0fc201ac0e083f505f2)) (q (ReplayFast.packedGroup 6 0x147c58b8523219a145410b844b147e26945ac8ac0842f29144c8895313e2067c5fd41cb80d23a8c204840715a2277c4cb8515070229240e58a6f280e1c244da852321520b840f3827d12aa28140cf83290db6224a0e5cb17081a06fe28f8a3283732644206898a82e710242028b5a82cf213443240699d461f1c1d4801f08e225e456f8b6316da06e40348a070e8a59c4050816713a2073c151878882cf11e4012944680d306e475183a90f8e11e401283030e620ca40df8b6100d20b8416c8aef13ea0dac11240699d4609d45b1830307522db44cc838315be01a4a12859f14ae03440b389d1051a0c1c44388a302e60efc30d8ea482cf11e40128229044901a613a8b63039626641c183a915be10242388405109e01a44e8827b178a221c4448885042e22541e0816703ca07ac3158aec82cf228c0b3825484eb2d8c0e5899907062db41d48adf08e21a6c35686b315da213c0f5806913a209ec5e2885f04ad01a6151808900d106fe194873107523a8c3e38b6d037226641c18adf05c6067c06681bf114609660b986ad0d662bb40f5884e82e707947518adf081210143158aed03d607a44278aef07465094149858904ea023c0b9972d060d06fe75187c7037226641948383110e42920dccea316da2d8c1d48adf0f8e10141d281b916d22fd42d196f325ea1a6c3598a0714ae2bb442790310e620ca40f5853f1d460ea456f8b6316da168c1d292f515da07ac0df80d502120654184808f111201bc10b8aef04fa096229fc95705c6033c4518887214d06fe1d281bf2d810fe61d2945281ef049c75187c90f8e0ea458b847708d60fe420280f715be2d8c5b6893f186a318c2c28a4b0ac61bf45ac8ecf15da110430a8ae70a12123c29f8a5725721cbc43d4c639d462d8c3e38c6318d214044fa851714ae255c0d28c71819e14a262fc52300e930f6537840d149103de8668b17187a147c22580f6987b049c61e8c5f2dd23a6a07bc3411d461f2451589eb0a460b64a13850b129621d451281a5101e03da634c403080e1c642744c63824e3a8c5b183a9162e11dc23585850a26112c5734c5f8a2a301a626cb6f1442287c3dd8a149823304450d4c479d6a39cc0978d6498831c1c39c4c3d88ee11ac2c185150b0930e654187c914c9304e6098f72986f145c4a44c3588ee008c0918bf5023d2db65b687c70f822a32619c409080651fa617c2990441308653287cb14fd307631d89aa9827304c53587c114cd304e3e587c31515304654387c314c9219e204840310cd303653f8a870f722a0a605c7bf14fd301e23b870b2dd930160129130854311ac00c829f01190a5e1508296980711e4a334b7d88d600645be4bfb819a5c425fbc97b12f21f144b74bf58b4621e25f9ca8f0bbe44025f8c2a108f2009414bc29704412d66204840516b12f6e15586d8978326e451c863d14e519be4e78a6f0cde2a0a5dbcbc114dd2e9620183f69747102420282cb05ea189c5844ba19d4611e40128221044a42b4359835505f22e725cfc479004a08fc1124b9d973a2e7c53587b914d12e7e3df87c515192e765448a8b0f76299a5cac34f044916ae4c7896f140216ac4a84b8f84ea08825bec1cd01192dee20484050d5e40ea5b7cb6f151a1f0c5344b6f8f921ef45354b6396c62a243e58a68961b11e4235840908062c343474b6d95161ef45444b699d462d8c3e387bd0ae62a2a5b3cea3143e28743dc87c5144215cc50a4b65936a0bd450d4b638f8e1f245334b6192ae1f1c4a44b5d838202825adca2f220a26925acc6ad0c452b1620484050c4e5ce4165908c943310242028ac514312d5e204840514da44144d64b07960e29fa5aac63113691ce639c8e0296a328745a1c62d142d2c2e58596f914592c2e3178b0a965b288c3178a4489b30b7426c4b258c6a18dc51a4b1f8aba25ba58ec403080a01cc22d4b1bac56367258bc4031d2d2c5651a8a390f7228fa427c84f13ad2bbe57789b8961f10242018b0d8e121832585c62d14692c2653f8a77160f18d44da4b0588f211ac85987290e121a3a576caed14f52bfe51a8afb8c6a28ba577c9a30f8e26da576ca790f8e2862573ca0f146a1f1c51c4ae3950e29fc3e08a1a95c311e423b82f92c3a0fc256fca8314fe1f1c50d4ad994ca2a0c3e28a7e95a711e4012823b04492b4654387bd15052b3e1149384958f21cc1594aa388ee2a8a0d0c1a1131e06ac4c34ac5a20a268a561c44b1ff92b063188a2e957f058cb054985930a270419589e8930b0c9419189bc834306840cf8a14928f261450081a1128d2a9623c8aa4957b1724b22449b887e126c017931e957711e423582452e792ade4b389fb066a287a557c0cf05d643a43904aad859a445a555cafb2b562bfa331c46f0cc52aa623f84e126992a9e2a495f8954b00941124aa182862a82551c023023e0d640924aa182ee520a54ec311047e4c9254dc17b20f52a5e09c8d7c952b00b422694a895271244ac04a919dbe170476c4a8f9aca23ae8838ec4818b23ac0628135027235a251ec013002a13d42668473086928ee760822b1d65280eb588481083d26866398c6d177e18dc64e4983859e1e943124973845e128412880012105202689388d10b8e1d44ab591b8858b32d44048d0a812f163488e90a328420b1404b493d85ea0a9c89148eba9d635723c7c73f0f1d) (q (ReplayFast.packedGroup 6 0x97416a41c988ee11c40bf9438838b11e460282892d7a04f607b8bf1150e009493a829f226103e6751806b039201ac75181c50f8a03dc034840908062b7c5108a1501f22d9c1fc86ad0d961b8c5768607168503e603481c51d461f1450a80f901ee01a412a8a2080d73a8c0e287c501ee01a40358a21142a04f412ac5d910f104f675181c50f8a01a40358a15038601a40358ea3038a1f1450a80f98332073c034898713f61cc475187c5142a259c55b8b3b021a221c4458845027a158c5088c37071203dc0348a211d462b7c066825901f101ae75181c50f8a066423b802303ae049c0ec8b9d15b20e6403581c10ebe27244c7811f12a20d240e88a010e620e24b8e85ab110e162407c929d25ea1acc52f81eb13b9075e0ec81cd12dd07460f49044838b03dc0348479004a28745458399038a0bb40e8976d172a0fba0e8c069143a3a8c0e4c2ab03b22b620e2c069143a27d437f81c907be07344bc82a1068e0aac4bc89f501ee2a2c0348a1d03323a8c56c81c503ae30d44cc8957208a2ebc16e8a070aae0434b1941c993ea01a450e81c9068e09520e4c069143a27d40ec81d1039207dc4ab4255839a25e20e4cea315b2299c0348a1d01ee2a2c1cc847708d6008c17b81bd03920fbc4cc811f12f2160c2b081e921ba281a0f4c479004a07a20e8cea300d2287407b8a8b03b22b641cc8479004a21bc44181d112ae0bdc0de81c907de26644bc971d140e07a63a283512ce208820e8c0f7151610140e880cd019e2664b798a5683a301a450e89f503320734294897881ef01a4751879301ee2e7460682550f7228740e881d91d461ee4155872d03d20e4c4fa86ff08d600641f983f506420d441a989d1011a25e415388111d263a046af8929026e08bc3b141e99d461ee44fa872d08f211dc0128023140e0e2c15583f3154a0d944bc812303d226dc17a8d5b044d07a6556832f0dfe0b6c0f489e103ce0ac41fa839713320d3e59d8ac7110d0ac616482f712ae509c43796f10562204a0f4c2db065e0e545bd8d5b14f20bdc0f48957284e21bc441881316760ac6067899914ae16840c842a785ae0ac20e8c0f700d23a8c12a87b9143a1e4c6068b9d08f2009417681d11ab6089c14bc2ed07260d3c1f841d185da3a8c3dc8479004a06640e281d703a226644ab8979019a0a9c5038393069e0a5c1f742a78e5a0cd459d810d0bce222c2ca884514ae04f42b1850114950a4e23c8477072659ba12ac069143e3a8c07b8793181a2e741498255054d0a4e1498a7b01ee2a2431a89b8854f01a450f8ea301ee1e4c60682f5054e083a149c0f700d2287c7518793181a2e7420484050c4e095616782cb055607641fa41bf80be109c86240f78f263a8c23b846b08e206fc07b85250a3e14644ac850f14d24334526857d14b216b44fb858d019e0b748248ed9119a172cad440f7961e06fc07b8a38837f2c3c0df87931d461eec12a8a5d0606148c58789f10a3e1454522895305ba28b458b850b14a60a4c5ab8427089e4312149c4030032007c20281ff00ea42e212ac72d1d461eec58b86fb0526149428f851912a2143c8668a4314a209544f742939d461eec0df829306d60e8c37c8a428747145420484050c7a269c882862f148d0dae515851514450a4e3968ea30f762c5c206829314550c0e23c84770e1a380c3a4834f05710a4e58b840d0df6148c866850b129627ac5128255897a032e2fc80cb2c5906fe3c98069162e3a8c6268515142206e6587851f142e10345074069962e3a8c1d480690f261ef46268b6d0a3e14545878a39149a1034539406980d206e45448ea3075206fc57382550c7e2bba146cadf03d2079c5768b7b109d09565448ea315ce10242029105039718cc57641bf80d206e45448ea307522b7c5468b5915da18d458e8aee83732c3c0348b171d4629cc0dc81bf187106e60348a73162e06e453481bf8a3e28e42068515149906e60348a8d16b229ec86689f705b203dc51c81b92236143c29286e314b2256485f80cf0356278c9c6838103d6416a0dcca730c6226e207bca73162e10f42068a4d0e16446c5e040699d461f2407b8069039606e45b78c392ce21b8c88d82548373072c07b8069162e145458781bf0a3e2dec13a850b07461accb3885730f661b8c39587450b12148c88d828d03720e0c18189a7148e25341498a40860710344d68a6d12a6294c149c2e103d2033c21386d4851b26945118a2d129628944fe8a2f05c207a437e80cf097a0dfc82f41bf961e2c5c61e81be842f43344f941cb81ee01a458b81cb042e145414682930a3e2c3c13a4293962e15cc28f8b0f052628cc4d28a2d0d5a2b02149cc3d0d5a0a4c20689ad0c6e29b2149cb2d148d0a3658b94070a3e09d41fc86e3223509d651f8a75081a293a10bcea30f922c5c204840516de2774b79838114a2085ca0390cd2236441452e89ef0e16297c16c8a4303d61034515852512a2033c9cb42179d4630e412a8b6e839703dc0348ea30f92072c5b78c3913ba263c10b825584aa2c3c52e425593562d643188a5e842f0e0475187c9162e10242029407219a446c8828a5d13de1c2c52f82d9148607ac2068a2b0a4a085c4a841cb81ee01a458b8409080a147c0e590cd220a148c22589d9131228bc4f5894b03d60b6406692e4842f4c04066905c839703dc0e58069161e) (ReplayFast.packedGroup 6 0x13be0678837107e428c48d84ef0dba14a229dc407080a038427f417b88ee11c40bd85b28a530bac39044f385d60b8c50e446f80da1edc50a8a110aba025c47185ce88bb1a84986444183de524a183c73106fe0ca4183442780d2101c20280e109fe175ca87406980d201b450f40f780da03dc54643f981aa5caa1f3c58f14b50f4e1bf832907850e8e6c887591b1507463f081d085270e6414943958cb62a7204bc7bb012d0e4e0a8941885e706dc179436b848a50321a3c2dd05650c0e0288ca485ef0cfc60042db805e104a158c7bb166d0a9e252975485430be442542978ba2243a146c2912cd90a26383845c84eb1294b89406d8e9601b212cc4a510a5085e016936c83ef11bcb1241eb88da4a3a082c459020907262379276838b11fcb2b41af8926574209fc199035d04f62ab8ee681f3127429d40cb80da01a450f82ab150501b609e8ea300da032c56c82ab027e3a8c03680cb15b22e7409e80f908f200941f98ba124ea089209fc13d1d4601b40658b9d15b203e409f41bf824620f2065c1bf0a42032c09e80f901ee07240e2895b05560fcc0f5835312fa066c74041eb81ee03e409e81c9038a256c06582ab154a0fcc0b0940506a22a8c4be81ed14150716065813d01f204fc07c813d0196071460141c9819604f407c81c903d60aac61a83f3038a0d4cb7541eb839206fc065813d01f203dc58b899d05560e5c1f981f7207204f407c83f3003207acaab80ba83ef23b40c395bd0bc90726065813d01f203dc58b8019039226741cb82ab155a0fcc0c6819111da07acaab897d0ba220f20f5c0f7027a03e41fa82f513760b2c0368a8b08f211ac20294050d2e430431a8a7c8393032c09e80f903a20714b7540cb837e04f407c80f7150e0e6428481c914aa07ac13b80cb13e60a5c9828a0512ee30d4290895505d6033c0f689970ae6168c34d96cb011e099c15289df136a079c84541ed8336043473540cb837e032c2908954819707240df8ea301ee2a1c2848a5503d62c5c09e80f9073207b41f88abb06421bcc2048403019e07dc4378875214623042898a49097a412426b85890e9a0f9c06586e30c0e29ba0f6c06d174604f20f5c13d01ee01b4543839901f22e8c1fa41c9827a03dc0368a87073203e40e483f505960bd42048405160e189c53c41c9839204f40f4c479004a072a0e4c13d052a01b409e80f7150e0e6407c83f5080a102481e8a7905ea2c1a0dfc06d037e072453f41cb853e08820e4c1bf1466072431f89b4839304f407c80f7150e0e640348a33039607241f88479004a1694adc41cb827a03dc543839901f201a41fa81c98c7e2d920dfc06d027a03e407b8ea3081210140df893d220a2a2c58a863314f906fe03681bf16b207244db89a50c6626ba0e4cb5915fe2d6431f863714f1071623c80252ce21d1409f8224837f01b407b8ea315162c5431f89ba80db04f407c80f7162e0be40dc851500da2c3c28f81c504e901b60dc8515027a0be407c80f7162e01b457083f10732380c384851f04e901b60dc851f0372145409e80f7162e10140e4830300da09d452789f9280e433c2858523137629f452d895b05b606fa0e4c13d05f203e44258abb03920a8404488670cde3a7a0e4c0f9027a06e417c884b054a072407c813d05f206e400f8471215a02dc05081ed07f1072600c801f18bd06e609e86f90372072451980f9027a0be407b8a8710960e641f88abb10ce30f458b41c98a4a14640dc821701f204f417c80f703722a1c1cc83f10642299437f8a4912aa15740fb88751182143c9bd8a54837304f407c80f71d4611dc235847103720724535806d0a32143c2be8a4f0b5a157474585c51db1072617c81c58556448a0dcc44b162d04f6034813d1d4606e450a81c9039617340e241b9827a01a428a8a1103722c5a09ec069143a3a8c07c80f71442072c4f486ff15be0b7c3e28a1503d221e44fd832f03d604f4573425582da39aa0f5c5090bca284c2ab851314220acc9bd88c110e907a60348ea3143a1f1450a81cb13d20b7c37f80f7144216242cf85a31426261c06881e913f60cbc0f58ae704b2412412a425980d2287416f880d118d09562898a1083d701a450e82df03d227ec0688ea303d623349d7828d0c6628620f5c0d1162e110427941e981a201a450e8ea315be03dc5108409080e1d1485492752ce21ab44278aed071a07ac16388cb0c5a412450b87151421072e86680691d462b7c07b8a2103961c5c5ac8b5115d9072e7018adf16b22bb45a88403296504f65ac81ca81f303e4866806901f204f40e48199038907265878a17162e1474508840d0a4a283a0e2c9e9161e285c58b8949038a28442068a0f0a1e1ac450941c5961e285c38585192236283c31e89a2827b076407c80f708ee101c2388405027a0b441cc839707260a4c1e78a6b141626742d9870d09fe27e452d832f2d1104f609e80f905f20fbc0e281c9027a08fc36c41c981f204f45be8b0f167a03dc23c847708d60094112835303d2160c4be8a6b13aa15849f341c5827a03e417c83ef08f211dc2358025038a08941a9858308f211ac34a80f910ce301c4e7897714de5ba464041c5827a03e417c83ef08ee11ac1b28583180e0be458b9715160a1c244bb8a6f2dd217f476d413d827a03dc5f88a8707a603e417c8019003e008c0e287b30392)))) (q (q (ReplayFast.packedGroup 6 0xc1e4be89790f82259a178c6f9150d0b9e2d984fe857720344008ea285630ac453583e713390ac6158898f0b1a2632158c5910b2a2942146ca6b12b60a344ce42af86a60232146c2eb261d07b615783450b45079e3f1806d03b20e6414f940506a21d7c556897b186a28244ac81ed2d7e266a0d1c4770e2a5bb206cc0892a9d0356387873880df079c51580d9141e28cc03782b1146a1f2c1728ea305760a343ea8a3901aa068c44b89150d89068e0128019003e008c1e982c1207e27f4190834113121d145d9896881ab28e45078a3505ca1f2c23c80250032007c01181990352068c4b48989074a0354362891b21a20f4c4fe8745022e2ecc0c683590587026c11042bb941e28ac1588a350f963a8c17280250032007c01187fd057606a40d181ab12d226244a58c6f0d5627ac42989fd21b623a215dca3f070a28ac51a87cb1d460b942048403080e0f2444b89150aea288c38882bb0ee645ac75282a90c0e0b9a15dc38b05e10ac650781bb056228fa037ca3301b2079c161806f03771f6c620806880df079c06c8a330586283c5158a350f960b9475187d514720a341bf86c51222246c44190d1060e01bc4c48c7506420cec15d89ea80df079c51580d9141e28cc1618a350f963a8c3ea8a39051a0b943628911110603540dd806e860f06640d1898901aa01be03789a504fe09f44e189d904320c1c4fe437f946a28e450782e514561f2c511855d0aea2464473837f03462624213852686ff28ac20384050b9e16249be428d8a62283c5158a350f963a8c3ea8a390812101c146833b065227ac4fe871921510a365158a35141e1f2c75187d514721bcc4a58529123643440d582e50812101c9789729078a26244ec837f200627f414690a90e2a0b9a161ca0f145610242018a3f0f860e1475182b1146a1ff417282c30722252c29881ab0e220f1444b89150ee614a437a860714590e465158a3f0f863a8c23b8409080e11c41c88a230a0e16b4512858d22d63aea1c8c2e5070a1f0c0128019003e008c2ba92ed1222246c4b490d125ee068c4c486ab0e6a27f2161ca2b147e0ac451a82e50f8611dc2038471080a0bc41c58a230aea2444851839118de27ac19189fd0d5616cc4c49035058628921c8c32108ee11ac0128019003e008c4b4857f06720cf419389eb138627f438986850f1d0e2e19080250032007c01186dd057625a419c89ea85e310240128019080e007c01185310e221bbc39f89fd064e0e2a158c7c31d461f9451c82b106420cec15c89ea85631f0c75187e514720ac449a90d1125e237c396904d14460e4497c81ab05e10e4617182f18a3a252a158d423056216242c689890a76289206cc1e701b205cc17883990fb21d7c39c87110e0e14c2178c0d903ce28ac51f8a330fda3a8c3df828914690ba6235801906d20d9c3bd83e303d30234aa741cb852a072a0b9c29503d1036651c806d01b21f8451940d9947201b40f380d9134a0ba40b98a2e85d30bc451c806d072228fc5158a250b1a28e4396806d0f6e28d43fc82e916f61b144ec8911071e562a178ca39147e1cb403687b714560bc45178391146a1fe41748b7b0d8a2764488838f223a1e6c15885890a7626221c8c7f30d610bc651c806d02e72c943f98a3281b328e451f872d00da1edc0f38a2b03fe0bd451987f302e628d4379839101b2244488e845d056227643b2898881b34b0429489eb129603641784391946a01b43db8a250b1a0e44498891525822c2ca0989ea87231cb403687b708ba0e449c589d913121a6c14641e783ce28ca1c8c3910b2a50821c5c57b12d1079e3cc89a503ce28d4174838b0f6e1fdc3f587df141e28e451f83850de61c8448d90d1249e28b444983c287171e640f3806d1472222c173ca35134a18ec51641e7934a102400c8407003e1fc4291850b00da252c03a8a2514720b9c06787070e721bbc51f872b0e7e27f41c58895141e230414c82a313b2270c0f39503209523060368a390812101c38386ef0e7e27f436c86852e72270c13f83251d4922562358019055607641f980bf06d20d9c04647998f3228d43f891ad00da28e23ccc1ff02e61c743cc806d1472222c585479983fe05cc3db87f70fd61f7c5078a39147e0b94379872d070a1c8448889131236447485e90d128461e6422e869b13b20a344c48595144a1434280894b144658bc9808321278227aa449c88b147201b43fb8a0f04fa27645bd8afa87870f0c19f833b138627ac3408c3291171c3c422488992f20ce44fa4885943a2d4450b863b143121be19b89be90cb1dd4701485f9496291c3168a4490a71b74427d2c10e421bdc4f6484d93a227544e28981138e212e17288c4908b102494d480d9842286a386c409080e45ac38647c58812101c38986ee8f13031457a474d94261634510462f8c5e26ea397cbaf12d51c36377847700461cfc3b481231ae51be66058a648dbb1c442bdc403080e15ec27446d58812101c5848bb70d621c3c85746b1881210142d586228c5f18bc2c8897e8d4329c431a8a6c8c7f26ac3188a5c8c5f16242c6853b1351186e2c485910b1a266c29d8a588bcf00bc92845cb86ca11e42358695174916ae23c8019003e11c401184052ece5d8435e45a5929228745578a128b47270419d89bc8b4331946d2459f94fe295455789548a7f29fc53b862d14dd) (ReplayFast.packedGroup 6 0x8c23b811f056a1bc437185a5063e1be215ac403080e1e3c27486f9072109763b982b504ba043407980d51d46304c155973907e50ad612e86850fca1e64b9c8289219a1cfc2d5425d821a03cc06a825d0ee63a8c1f38c1084bb03cc06a82f10ee63a8a086c403080a0f24086817b815e116a086c0f3079204347788519021a05ec05a80d501e63bc4388847908d610242388ff51c061da475186d905e105ee1ad83c8821b03cc06a83c9021a3a8c0bd81d30a4a304a0bdc3c90806101422d80f307920354086817b04ba076c23b8023023e3a8c03980b505120bc442286d9158a5ce4bbc425d9d4611dc2018471004610140e08c130e521e64287845b059a0b2439f85ad0152048c0cb417b81e603540868ea308ee11c43838c13038216cc07980d51d461c1c1788c1305561c4420384050a5613fc16682d107de1e0436c410d81e603541e48479004a04343f687e50ee60d6c03880b503b6097437187110eee092c295853b02f6476212ec409080e45ac23b8023079204343b9878f0246211458e87e5175e25e44af863b12e1043607980d5021a11dc0118123023e1cfc0e08799057504364bb8409080e45ac5d740f381e604341b69092821b03cc12e83c901aa0ad408683630e261024203821b057e2b8c39c410d804600641b1846b011a1c4c23b8409080e1fac28f8ea3060e0afc1ab812327ee20f40e187d905b21f040868a0685b3282c086c10d1cd90ad6079825d079200641b1846b011a035415a8ea30a3e2b8c1b18713108a221215ac5210a260d8c38987e7143a0ad42848a12856b252406789670f6e284404c81990e190976079871306de0afa079c4030792101422d83c900e6017412e8579039e148406a851f0a26142407987ef06d24454058815e81e703cc4f489f905b227d2079c2b51226246485e880f01e50b663e08ea30fd61b52079c579069e13cc07982d9019e29021a7d3b112ad0b6638284f3068e5c241908a1329460cdc4e342b58aea1c1416c84f3069e20e485e82b485b3256c4ab82d9129115d6525862b25810d3e1a78a1d1292284c16f9708869f2ae41a7970912b60b644ab434f94b6295c16cc7c1258109761e485210eca09741a7873f0a2625ac4b1896712821c1437a82d9068e21d4407835b00ba5c24284896c86b7100c202845a869f09742ba846b0032168c1a78ea30ed61da45d7808d047239bc75281331d550d3e2d183c90a26097439f872b0aea1d942dc80d5080a0d6c28f862b069e1f640e185a91d523a0c737930b025a37ac755876d11d916a6151879a8b470f24289825d0e7e1d9406a85a304ee100c1e4851304ba1cfc39585750eca16e406a84050fd6147c751862b069e1f640e187db0df20efc7428e890ee20dcc2d4930b1bcd1f6e442867f0db10d3e1a78a1d13d227ec4a486f7065a2ceca158346869f1be455c834f0f8227e4635895a869f27d45038705069d1f664cc89870f8226722d1ca8713e6286c2d1895514921c140d28b1306b7147c571425d8eca03543cc825d1d462b8c1ad85270f370dcc2d5462b949e292c3e08a108b571d7c74a425d81aa1fac2d5879906b6006400f80230c56380c3b9870f0f36178c12e96d88f371fac1e48073176d18ae20484050c560f243cd850908060f2400f84712dc91e6e20484050c561fac3cc879b0791183e387911086b715d406a84790812009423884050f32183c75187eb0fb21b0c110835b063e0b3c701862b0e1e14fa3ecc409080e0e6c8b5831e8c1f1e643b280d508f20094571860f054630ba307c0d50f321d9457187b70aea149c601839b063e5ce43db86d88aeb1d9406a84770046048c39f87990aea183c4328ea30a4e2b8a307c023079211dc08f81c302461cfc2ba835b0fb21e643ed82412db201cc3078807176d1f6e1e480bf2a9e01cc3458685176d1f663cc82a3053a08ec3eac60f176d15d623b802302461cfc3cc811f038611e42358409004a00642038405011a15d41618e0322d61c3c3ba822122620314148903b15e91e6e0398b08858711ac00c808d08ee008c08f8479004a0b0c05d45758eca035475184770046048c39f879915c60c1c2358019011a047c0e183c9087a380c3cd97390aea553a3cdc46b0032023423c8025018a08843bf82992a9d1e663838e028ecb11e423b8025004607643f787890eca048c1aa8221052a0fca3b2c1d90fde1e243b2973903b21fbc3c48479004a465a3c4c3671fc91d960ec85b9079210f4235840300321014046954f0eca02ac22d4765aa9e10147f88d9f1a8e35d46c4816326151d7e4c289fb10de279a39cd16b1d45183e20484030c1d1cd6155911286e30dc481946f98dea258c19389e68deb0ce419189648d8b222450e4607880e101429581db01c2538427f45a3917a286a2cac8d90f9d035623c802501aa1f5485085270441163605a80b102be1e222bdc6d9016215d67f88d5e8a4f1a1486940d587922c7462080d5176d109e118915885170a2c11341ed884e287c0f689e8884f109c4fb833713a5109e19f85a287cf1c1c20484070dde1cfcb9c8ad307e50c5623c846b08e220f418a80c487a7100c36783f6828f051caab42af86a20aba1e4c44b00dd0f0e1e189a6872328745088a1314420e444c343c3936e26a44dd897f07232e5c462438b934e284413e89da86ff11dc01182190245)) (q (ReplayFast.packedGroup 6 0x157c53440cb81b201ac07b80cb0fba1f845d280d4821b5ba458f896a819701cc7518bdb15b2032c15040f780d601cc07b83e307be01b436c8a8281ef073423b80230382047c039846b03b215f406c80f7079205ec5d78bf71d461f844bb40f7839a11dc01181c1023e41140ec87dd037205ca035c0d900e611dc08e80f700d6043c586846b00e6036423b811d01ee01ac08781cd0046070408f81d303b215f40cc83a907922b6475183e302f62ebc4ae8941019a04320bdc403080a05ea0b9c4770046047c235857d149a05cc4bd406b839a11dc01181c1023e11ac0ec857d023a11e434a86970fc207441c38ea300d62fdc5268173941229a486f899a823b11e423582ab053e1a5207bc0d900e611e423582a107922c7407b8241023a1a5207bc0d9054201cc07b811d8fc22d6403689b9151218d453d40f781b20a841cc807308f211dc235868f0d2a03dc2be84770812008c2028b090c4e0b2c1f685cb06a206fc4bb40f78fc6079c1f940d980e603dc06c87f50fee0f2458e86b1161103ce47b818e81b30f24201840501b201c422d40d980e611dc235857d0806101407980d908b504364bc8941013225aa079c403080a116c039847708d615f407980f70ff20aac23c811d02e6380c3a4807308f211ac1a8810d2a9e444434b417380e611dc235857d01e6047414980f70ff20aac58e843d08f211c4202819307da380c16682cb05ae1d24145808d02e6028c0eb837f1c821b4c340828c83af03dc3fc82ab08ee101c238840529ee075a146c01900e61edc00f8023080a199cbb081cb10be07a457a855f133e2d7c4dc41738032007c0118405018a05cc4bc976115e50236039847908d60064046954f02e61a5a145c477080e11c42028159022e075a08ec07301ee11dc235857d01e61fe415584790032047438b82ed05160d841af808d0d2e553a145c0f70ff20aac23b840708e210141f682d1072e075e2d9965a823b01cc07b847708d615f407987f9055610f4201871b023a05cc05183f700e61c6c23580190d025cfc04641738bee01ccaa780c502be1a044bd896312c2139c1a28d62823b01cc23b846b0afa03cc20280f70ff21c6c29585f705562c7421e847107ba0474aa780bb0d924f440b9809b0b662274a4f802f1abd05ce012801f08e202840fe924b0a750476039871b021a2e7c5d240f380e603dc1ad80d90e4610f403980f706b61fcc07982f908f211dc14983ed161a553cb37810d88d6006415740f380e611e4235829f01621a54433866f1fe2369206cc0f7075211dc01180af07c607340e0811f175e1cbc0eb895d128225f4043897a81ab1024202853f220a2eda039c403080a0f2421e80d501e601cc06c8ea31826304408e845b219a149c3af857b2e723a5206cc77301e6035403980d9057604740868479004a089423c802505160dc208ec73f0f3103661e4835b01e604343b980d508f211dc0128471023a16cc0db86ab044a0a8c06c411d879203cc44587e5163a035400c8407003e008c202811d02e613fc169976104bb072c31781e98d4218ec3188a788397297460e8a6682e70f24038810d01e61b74295411d8ee61f941e48071021a03cc00c8407003e008c20286dd0a5613fc16997612c22035423c802508e2047412686c70da60a8c110411d879210f47dd96731c4d01ce086836900e604743f6873480e704341b481cd079201cc15296d90ee60fca08ec10d06d207340b983f30fd21dcc3ea410d81e6035423c802503d20ad415d81cb01e603540f482b5057611e4012974103d225dc07980d503d20ad415d828d05d204341f682cd04ba0f24b6c807311da047439f8e030e1e2eda08ec477080e11c40118405024604742d984ff05623aec746812b1cf10ad614687e903d204340798409080e1e648b5873f056a299450d8a0503520c9c79d42b583d225da146c1e9021a03cc06a83c908ee11ac00c8ea305e2304438387891c061464046857f062a25da0f4c25d01aa11c420281e90e0e1f943cc87290da21b6416582991c8107a612e810d01e603542358019051a3a8c6098789055607a2146c25d021a03cc06a83c908ee1024203802322d60d6c0389611051a1f1439f8769024611dc2038471080a31a4873852b059a447c173428d81e610241468ef10ed243da146c3c900e2101c204916b0fda043407980d508ee11c4202828d05a20ad41d0839b2d9a13fc1588e8d1d761be454c8986856b0a3416783c901aa2c740118019080e10248b5825d003e101430797611e361634369428d879201c407980d5163a1fb4180802300320974b088407081245ac3db810d08ee009400f8471080a0ad4281860f051a16242d984f9031a52bc08e878f0de20b0c0fe86230d360c1cb618a7113e2285c57c8953172e1d82183c2d9069e0c1c2e48f96860f1b141838b971256213a1a7c97d03522882183c79d075a0e3c4eb42c3821a0a6410c82c2851b0f2406a80f30a0601c4011825d2c22017408684770a76047c1838ebb0d8a2e5c427891112324474407828d282a3a3494a8946860f11dc011811f060e39acb618de702da2642183c5c305b325bc4a881a514290ad61e4807101e60354011825d2c220174203840922d61fb43db8b1d021a11dc23885ad056a0b6415842b588ee11c42d680231d760ad416cc18f02461cfc84d852a856b) (q (ReplayFast.packedGroup 6 0x6ec3db802514421d34237402585c65c3c41b8839012e237c4be83412099008e039801900d201ac3f8801f01ee100c20283c908b60174287807101ce1edc50a8a4305b229a4528896f0dfa12f41a084d721d65c3200fc07308f211dc00c806b037601a41e48403080a1c8c70187490fe211c428785ad08b611ac2be87b701de007c0128a6b14d22944499898e803f01cc00c80690812101403581bb0fe201c423b846b0afa100c1e4845b08e2143c2d684790e46380c3a480ef003e008c31381e5262e03d406587b7134e2844520838b13b60b840678610804b01cc00c80690812101403581bb0fe201c423b846b0afa100c1e4845b08e2143c2d684790e46380c3a480ef003e008c31186cd0d364c5c15880f50e56017406587b7004a1e5c5108a8d137627942ae827d1fa50096a0b89308047264c53d8a7d148e021c52f401f80e60f24201840500d6143c00c80690fe206ec23b846b0afa116c23885ad08f21c8c701874901de0ac4011801f00e2039c07280f50e4e032c03680250c26056c0bd81170d2e0d6410c81fd05aa0c6c0ae41178806101403983c908b603d4011801f00d6143c03880e7003201a43f8847708d615f40dd84710b5a11e43918e030e9203bc07282b102b602d43098727022e1b4a0adc61300e60064034806b0fe211dc0dd84710792101428785ad0e4e11e47b686171efe045e98386c681df01b4039847908d606dc07740f580e611e423b801900d606ec03483c9080610143918e030e921fc4238850f0b5a116c235857d00e201b40cc81a101df045c0c780ab014623b40ad83590d2d032e58e83c880e301cc00c806900d61fc40dd806d0f6e0f24292850f0a3225644a8895b12a6253c4a686fd0aba025c39689210bfa1d6a035c06d080610141e48b1d08b601c40c9801900da22141e48b1d01ea006403980690ffa2d64036806b035618fc52f406b81960f24036806b0a06217a035c01909e60f24201840508b6017403880ef00e601a43fe81a300d605cc48c8a51101e5c3a0d1c06d037105ce039801900d21edc035884912320c841948341101e5c3c98789ff12da26343a28bb281df01b4039817281970f24201840508b601c400c807300d21ff426780cb00ba01b43db81a3034203bc48c9433037307a44db40ef901e03ba0d1c3c90806101422d807100da064a07ac3c90806101422d8071163a01b407a819392ae254c31d894481eb0f240398b1d00da03d40b9c9b902e62a2207ac3c90a262c7403680f5148a292c31d89a681eb006427983c9163a100c202845b00ba01c403980690fbe144c28485dd01ea178c03687b7032628745388a8b14ae068cb84872d070a102420288371072447446f93030eba1a6c4e886230546022453c884708ba27820d1c979034a158c745419387922c74284806d032626a431d8a5283270f24201840508b61bf4039801900d201743db8aae81eb01b40c981a3003213cc03980690f6e03340dc819f01ea20fc48d81bf14962a24545893314ad06fe039801900d21edca19806b149906e6039801900d21edc5088a13143e24cc51041a39322266431d897e832701cc00c80690f6e25344ab894912b6253c425894282af00b4b77410f9a7234dc1058d1481b312dc47e931e811b5a6c95b8efc80db01cc00c80690f6e10242018405161e18341e486f100da200c290850908b601742cf406d961e0f2420484030c1a1c5c38a86f107ee01cc00c80690f6e11dc235840507a62c743648681248a116c0f6805d00e201b474a837506f6478c3fe85e30a12169404683c3109a09fc749408d804a045c179945b02ad01b620484030c1a1c5438b8b0f0792101422d807100e60064034847708d60fdc922868107a610f42eb87fd00da181c1bd808c80db0f24202840308b610f42fb812709ce01b406ac0af1abd01b658783c9087a01cc00c806908060fdc204860d0e2a101422d80710bae14ac27c8717163a0c043fe87a701961b241e9847100da3ba405d406d88ee11c420280a3299e12dc4588de908563a62035c073003201a43db86f30a521c84172894880331024201806b00321c54306401980320354087806d079201ac06c84770fc211c428185ad1d39006606a810f00da1fcc1e48b1d00d600640e685030fc203640d1401988061014087806d01aa1fcc1e4845b00d6140c06c851b163a1f84039847708d6160c0c9801903470ac412e80d908ee043c03680d50fc211c41e4806b080a140c2d682ab0812189c31182d30d9223b4b95401981b211dc039846b0b060064087806d01aa0f2406c84770fc211c403585030b5a3eca00cc0d9021e01b406a87f307922c740128019003e008c0e5856112f22be431d895e832711dc23885ad00ba1edc011819903820f8c05782b1023e3cb44b6897912820bac277970e81ab0f240c980d500d603641e481a3039a01cc087806d03261fe41cc840503720a7c1b2829b07da0b2c8608b08837311e4235840908061a5484b41a380d6036403981a3079203540c9c51900d5043e0358073021e2a2408ec5190791043e039806b07922c744dc810f023a05ce31d8a72823b100c20391cc821f01ac03983c9163a26e4204840309c618ec3068a72821b0bac0d390d481b301ac28983c8819714aca70853a80d701ac06c807301961f8c0368bdb150503de0868a4d12f6) (ReplayFast.packedGroup 6 0x4ffc35893a51d291ac61028cd88c5f1b142478361096e22c44148e8104ee39b4b1a862f1d2d136e13b96d91a050d8674f862b0de21ac402e86c5233a09dc01a96490c0a180c05e86f31d2a09dc02e8211040a0d84751906309b51bce01a96492e691bc635886db88923a5a358c6db19da3bfc3628e810c561ac4023927d2d423bf41a78f008dbb466466146db8db618e466c46db8d8a2afc74046c59cda02946f486c5091e12dc45888a9264213ac02088290c560bb49448bcd02c21b56750918d1d391b1631580af19da02bc0528cc7091e12dc45888a91052011c176928917be47e40b084eb19d2463467242af8cb6502c15746bb8d261aae34b877b0dad18ae3158e9a8d4312a41cd8661056918ae736862b0d42029c74096b51bd11a86059862a8d0f0534b2e4653829a555a315c62b0ca61a1c74086a10d561ac60518de48d57123c74092b5116623442e4862b2a16133c8dd8e968d433a4c74b8e6d091e4ad445a881911724554459884311a217241fe8537025a11ac2b486a119b23a7c40d82050cda00140328287033e4e8a350d5dd091e4ad445988d10b92542c2679381025a210c66c8ea110365ac400292471d391a1e3298685814a37a2329c6531d025ad4736466f85ca4b62329c6531212011c00f861325d20934459960b0cce40b424783fd1cda05b42358e9d0c92593c7504653808e40b424783fd12125b8c96d801f116622c4275824d0c2620a494481611cda11ac8fc86491d3a18fcb278ee48c7f0904a2d8223002e48ac0e7814d27e918ae74d862b1d02123c95a84431cda3364b5a8639814637a231ac0a71bd118be33388ed1bd118ae2248627815e3362311c5c90c0d186e2e483b5277e0a141c688d28c2f20a44588bd284fb011c205842508b60fdc1088d0b19fe17f4974801f18da2eb413e86130db231243f986388c231d64ab58f5e8c1f15341bf460789f2596493945f3805a526a27cc7592e6e13e22ebc1610f2616722e5c4ad073516ce256847f0b1916a62a485a88b57196c11f95948b53052c1ca45a58a4e340a2d1c65523dd167e41395128b1b150c1cd457b88fa15deb6b81b08aeb3a7c1a78e9c80d3121c034447d88fa3acc1dc8ea48ac34b242be455f8efe479a29fc5cd0b863efa29dc5f722690496944905902c2093434381248a53123c023963d2c0613cc73645279c4202ac7c345259c5258447d1451b91ee3aea287d733017913e63ac919089e723dc74a447189520e4423844ef8bee13a6244865b20dd11f61da967688f3133c8d9447784e20882238c4a920da0dfa237c74b20d111ae03d92a288bb170ca898efa885b12a41c5442b805e2f52203c6cb080d102611d9622880f09143b792e6880b0c4c112440389520e6a026d1d506d1006600c804c87df0064ba143ed803215da071c01901c50f9e00c972087a7006483943cb8032419a1e4c01924a90f0e00c9212875b00649d4439b80323dc21ccc01924690e4600c873a871700649344387803241d21bfc01908f9009e00c802686e30c34136822286df55f443596fe86d3006411f817d0caa12b4839827128de33cca26831303c617cc37786c70a9604721b2c0190caa012c256907304e2395c8e991870be61b0436386c9074a169c08e43618f6e0edc1f986d717550d7e3c2835086b73e047bd435984e242021a8cacf273a22cca65434f8032584a18dc655087e123ca65949f116217dc8f09216862b14d447a43078d9a4842179d52125b90bc6a7d8bf90ed243dc2bf42ed84a24ba2175c9170b824152004cf6700125aec92c42e9911a194a173d2bb25b10b9648b88b085b317f4a6c8bd2858754c41168008857700c40ac922a856b5b1c11242b18a6a16ec2b442af8cb65c8a0fec01903fa48d482242ab9c2a170470d42a5a082144c9c042a3a496014a07cc0f910f50a861db828685374e0426784890b6a1a5c09395e0852704ec864428da78e0a2e41495a084bb1d9c8f942198a6206ec297420b903e22ccb8041fd8952080a0f6c143062253ba0f4c6bb0795079e32d822683cb1c6417782bc83af006490c40858ef21214a088229010a2b2423d886c83a7466472441d1a37e46ba0e5c16d093e04c491e41bf96e22dd42068b7283771c5465e41b991665aba0d5c8b72d5d068e26793b28343112c8a2419391da38d20bdd2bb2dbd05ce95681ae82b71524a30411d80323dac9e787b0822f0b8c36d90c6803f123c00f890881ef020cac28e9a81eb1c2427293b281df5d4440140e5ac165b8c96d80d100e1032e02884a508ae10d204bc45526a1021e188814300e753041134071871a2182037c2051f1901b61f1880280d708b47c9406982a6587a012c1350462020a011c64b001219ca00ccb170196006200fd2af08590066036801f089601bc00c851f176d0066039801900d2007c0368409080a200c3ff87230046188c3cf8e02804729bc5aa8a76803f01ac08e80cb003201ac0dd806d00e601a43db87231c061cac00f8023004a293c52289a7149a28444b586fb05c20392012c01900e2007c011808700e601a403587f101ee0f243918e030e5611dc0dd84710a1e16b4235857d0f6e025c37e80251426296c4b682e301cb0d0444d4097951a186c76c4087834e06ac4b340258046007c0358073003201a41e48403080a1c8c701872b08b6017428780710fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c111835f04523a5c2d294ab0bee3a8c364938e8b4b08a451d86c90b4a3e2c752932b02763a0492e85d71c39169601782290456460418d8f97026e1864740435fa70a088c222848f1f3e340c7d3835f121251ac04588b11d02049c098882907c6178c77b90f902c205dc9448e20822f123c08b94e32a923a7a08bc445091e10ac7c38fa32d26045a1afcf9f1f2604ec04542238a4a088c1af83510d9612148fb862286bf088c13b8525091e552448485a51a0622c402388290c46573ca3e80b51dee4adc7404351ac0a3e8a111ce930a4a088c317862306a20d7c74b43518456242445888a9105222e446c8485088a10947c98d0106a252ac1b2874b069e387c75d92db2dc64a242c3858f04f618b43e8462f8c4608a4b118fa706be28ea311c445091e188a24dc5dd2da1088e292844509361edc36c8909116222a43178fa30ad64e1496d85870452093433086130446593c35f449b891e18bc7d18f8f1f8615ac21585dd24ba126c6308127099e23e2317c445091e5524b318623ad264a92292c0491d4110a6a3e8ebc81f343043634049a69e0124aef8de88093111496e88b3103e40b4000807f01f23a0496b80492ac2466466c4049888a4b74459881f205a000403f80f91d02558422292dd1166207c816800100fe03e474081352586049c24792a5045222c4454842911722364450804925ae4d3c34d862f1d2e1044209856b0c6a17fc1a8835f0b721774921874b1d4a54d476040f9a5ae03e405a8cd8858b1944119885b10ad03e61fe848f01d611149a792d7205a000496e88b1115210a407c92a51166207c16285251bd202a4683962119da05dc67f822b23a23402292cd0b015238a2162c22f1c3a02a467f40f9a5ba22cc40f807f024e4a9445088b10d36177c31c82770d0a03e48cc84e128a2342c6769551025e3a5207cc2770aae049c03b85a50822104c26785ff0bf20b1492680f90c450b1613b85a50a4a0b12342c0772a92541c2d28533069518e62ef807f024e08a431786351d2e46642708cff1a1655441158d008c6b1044209856b099e17dc965920a8c5f552411785a5233233fa313cde91cda57b474a46239c4e02ac684443f9c4a02ac683431984760c64b41435f887e0d7a30dc7932531186670f85d7895a195413888bf08ee5b24822801d23fd15ae4768e288acb4ce4a5d44c18e9623442b241df8b92030e09b94b68023033c03b80f1106e20e40ef80110982030c0988e9a8a1f1d642b59098889302a47404443917e175c72b4415869e3e821b0c13b1af904962a9812480e70c4403941a38b8e12e445991cb101217dc0d1427da3ba106a08bc22f254903ae08b80b101d609f40538cc684fb112413e40eb81d609f408b80b1008e40b42248ce881d703ac24381170886136a13ec0eb022e09f4221844506c210542a484870a1e1864416928902c2047c00a925e8c3322ac9f08eca8aa31e14ba3450f890e136e8e3925e888703ac0a4844506c110560538e2084fb03ac08b8035090e11149318360822f111474981170146143a08bc27d022e03ac1b081490a92121c20a82110886210436b4443884a116c3588bb0882b09f408b84250a1e029426d821108b6457213ec0eb06c205242a4827d09c2071213ec117084a03ac13e80a3233a4f4410886d3082a4d8ca8d8bc2882b03ac1b0827d0146045c8ce85f7029216d41148549090e2424459912724b219cc33b857f0c921d2c8a390b106fd09f613e919901d5045e08b8639082a123c22189088a1f045c6f4441581d6466407583610a92121c20a85cb01791056075855106c1045e74980eb06c2052408b96850a1e105407583610292045c0478549084a49f4108845b0afe2ec405e84990dad15fe1028d0c882b03ac1b08149022e5a14287811706c203ac023848f011e105405e450f822e0d840758149245d10560a485490932121c32a837f0796090491591430052005c3c8944d02c2070c35a80910afe496c4158829099e17dc45088b1082a3e9c5498fa0822f045c07580af008e3a04b50902d06c2121c74e83991d4109f60758361029215242874117811e03ac1b080bd022e09f468185518292469a287d1a5017903ae22280ea89e714d42dd88c9276d13b6a278ffe81d73a6c075850f0c72123c14d80a51d024ad4221c44319b10a6e7108449198d03ae28786350a1e13cc31c80eb19b24b5c75040eb99b21a6c24783610d0a3a0495a88bb0bb622d440c88b1115222e48aa88b311a217242419321273637a474f8e930a521ac430c83d30caa13b403285510aa603ac936861b0536092474a44f38a1e1a1474089091166449c2e488d10c0e13cc1b0450f8c4e3a042878047205a011cb5083611d3e1224294cea11d3e0f2c74e450f8c4e3a042878e9b0a5202c466c45298a523a4a287c627121222cc89388d11d02023c1b0848f00ba54a474d8e970c46143c74a444388863a5a313c0b30c4e045e7498047003e1864b718909116a206445c91552c1603441b081410332081436d80650b6a08a408b8286824b0c7409243619cda0d843178909116220a4b1a86348c57466475343618c563a041b08047205a582cb71816102da13ac36a436186c202cc0528dea8d8b23b4753462f9d260d86736862f091e0d8425b88b1105222e48aa86c51d0218acb1a86f100ba028c36e46f1806a) (ReplayFast.packedGroup 6 0x57c0c795a515ca05a46c0471980661154501471781ba3a02203c0dd080e02ea387c4810b0e51da2d1d745281d0c4eb70949a84df1724307426b8b9a170c80c40edac76090424486552376033c26f971924da09bc13584050ede0c4c07e801d0d2a03b42d195c28df717dca5344078902033c26f840724d91be6018814684bb3f34b5a8f0681bb02bc06e4197892a37a206ec6b501ba121437c825d0d6a065c93f8d472d2602d43798e2108964d6c952425d8d6a037424286f904b91b6e017849508961b6ca4b949e8df305442ef82a729e9097635a80dd154e12940288197016a097493f8457124a13ac37c86fb0e1b1bd436d46fbad262c6c6238081103a551c7d089172e951be66ce8495089612dc458887f1aea36a437d8da28deb3a4c35fc22b1d290976033838681bb37a435f8d5f0d6a014437a927f08ae0a9c49284eb09f613d412e80dd0df21254225936711623bec7d98fb910fe1bee0b693ee8df3112c9b388b3103e4c7473640dd88ae12949e98143005e125432a844b0db608a4a4f80dd072a17dc35792d08deb065c74b46f1845610aa35fcd5f0d6a1afc3788de88de7387c1158e1c8de3014422b82a7124a13ec27a825d016a1bc436a86da8de3125401786db147642ec74a86dd827652da36dc02f20391b567c5822b1f2d1afe6af86b5094a01440cb927f08ae0a9c49284fb09ea09746f796930d7a2c6c7cf8081103e22ccaa393b70b8e402212ec2750d92178c8b2825d2ac91af6365823b2dba21e410142eb8c261912166cf8904563e520ddc49505d5065e8cc86b508aa014447d80b50d6a1204a24845500a22494a3b8603094a09d432a85072d2e083c16682c905de0bd428085870376065c0ed815d0ede19548d18747047e0dd235ac0111d311a9e0088d668d0b04cc33746598922125472844df8066116426f97628bcf05c4b1185f70452179a323c8b311a2059a31cc7852ead07ae32a84a903d60dfa31ac481057e1c643028c1a8c5f589c6f64405847e10122e2c7c116910eb6242854907a50d962e294f282fb1954138922d2e6903e625684850caa0d94138823f02fa16aca3781e1075a03e2157c14f055d189e124940a855f1214120922b002e0aba12ac16904a9188e0a183948c3712b40b0809b0c36166a30cd621258639aa295c4810caa475434986970d9214aa30ac6530179183e0b493be835b04dca008825104645540d683bf1ff1013601984810099158e2b1855d15d6073c5c545d7a966175a2fdc2850c8e0ea43e387cb2cca326a2ebc6ed0aaa1b9c30645298a5232d22d2c6ed06fd168e17a91ce8b0f49bc1bf4551ad2a3a9229dd4b321b114ae1c8878a8a5308146cc452599ba04ec671450f890a1954b1184ad21e20f4a092c22f0106208c83b882522760494287408b845e022a21fc5df1e25109611483fd8bee496a1c4c1371db50dc609a8ebe86d304dc09a8ff286bf04ec75a4351845604d4045431b8ed24912174c48529210a6e26e92b084af1d5c2fd8670844747743d486de83bb073c61d4171890a1b242d141678b7655ca092c53b2391045e29b952a81d71964307401181d600446af404d809a0d9208ac65b01b903962f18bb881bb08fc840404d8902195411f804c819f120442840739aa246646a64061998202ac6ab4049815a37a2023c25702ce05c2020cd210156390a00fc5291cd9004600f804701ba242c2ab802b0082111424783fd27d6424496a88b3116222d410082070c2a22a440c932100220182023c047003e01240398ea1019e3a6c95382290902242c2a88e95025e04d474094511cd9033e015881b1d2501ce0398525008e007c485802b0082111424793eb21224b5445888b50402081c30988a910324c8403084eb019e3a6c09380e5247604d4094862681cb13840738e8101e2177c8d2883703f64b2c8cf852b0a86204c1be87d30d7a0a6436340738a4a011c00f802b1036242c09392a7045201247c58c6508fe1984971909125aa0804103861301ca3874256827108ee0dc4363930903c604742ee8bf8808f1b6c00fccd9022e011c00f8049088a123c22c8033022a08a409284812ec6133c75097470e9601cc09b92aa824b3a7c2928117003e242445988b11052210c08a848f046202ac6f48e95016a51f474086a71cd9045600f8117091e03dea358073816a3a0200fc047022e14940398cd91d2624244588829006611641148049084a08bc115801f1d3e120432a9763235e475426f8e951cda0da493681251bd1007e48488b31086207c222848f07fa04c429b846b2c420004002801f267e045430a873707120ba2039c525022e011c66c80f70caa01ca07bc4590cc601ce2ab8445091e2424045946b116622c4093813b1d02207c41480a91bd24b6c944824d02c23a5403980f6822f011c66c810ba3323a6a023c48f0a4a011c31182291d2e00bcaa483510d96042c9958e81063602b405a8cc68217011c292848f1d2e55241a886cb005e188c1148223063610fa023c2230a4a045c1af86231d2e3a4c2478445005e4c7ca55918104522424459881f0caa08ac74a804702160a6c6838271263a4204676410b8b4a55847404047921222c44548829117223644598077088a0ff402392db2512161c126827b0c5a042c2e385630fa1042e114944d210207740858efa8b4b02a46f4435f8a4a)) (q (ReplayFast.packedGroup 6 0x3bf2024c44d0056012474e84910b7614d496c92c7116222d4414887f10320d646f492412b424a2a024c44d094a1954365802b009604f40248495007656449f69619012209340b092990d821eac31080b7042e24ecb1b8127027613dc2ec92bd265e076c1ef8ef4834300ec226802b2442583c8074049889a54940248e08827b1b2c71e8267015a247c0c38619027a208c40f9077116606847a485c903590eb636584a507591026248948109690eb613383d3123e169c94c41ad835a139a1aec1310a6e381a13ec4810b0e154c13e43598d96099c30d891e86a313ac2cb40f98d92015c2528655123e4eec07c816103821a0c2cd8ba90f7a2eea18cd1c105df08fc2409719289a005c20e42eb85ba5df2101c4810caa1b2c101823b2dba481c2c3904485cb4e4c2298013140506fe24a882910fe5c9c56541ad84761bea096c2452721047609d8eb681f316242569043277605840c081c10b3604745d486c70f820baa046c45119c10136177820e80970234051808d0caa06b4026812d0896012c1d6834f0152357c74080f91dfa04a49b885e7103e14fc9ba40f9805e12442e194b706a21cd45a0404b809a0234096844b009619540df80f901523a04a928efb26e2207440f887f11661cdc93f8fb28577124421540f98896012c6d08d75015236242e4913d116221fc93f84571b4603e449241bf815206fc74094b5089654947d98721092210ac1148358837f02a42258da11b12172425d88b110fe06fca5a8da2837f012c0548d890b92124422b892509d62414a8c412d825a0eb41a791991b3a3bdc7d0849101523cf409493b50b860c62096ce9b037e02a415d927f025a04f42e482e51dee4f8c7d04319a96e22cc00288432a590b962409449099e159c74e412d9b3a35d424094490e3204b426785671b450aee79e8d891e821204a248719027a09be26785671e8506fe05584ad0caa02a43878f3d1f3e06fc40f88b3276e49fc7d041bf9b3a5004114835916350136008808d009a367a07cc4912a7101360268f9d089606fc07c8fa8837f549422441ad81563a4a0afc43d25b104462e481ac81db102435e40dd8922527a046cde90e2e037435a8111154e057c1a7818f0062592424a80ed0162112c5e988b110520234000949f263e17dc267817108fa0fcc0df816302d23bf20dfc457037d044638b80ed0d6a057c01880b100a2044493f844b092a102c244826f17a622ec2ed82bb04920b94aab42bb85763ecc22e8f9685771724b5a8ef50c1e3bf2137cf8b08965ad477941118e2e125407686b50caa057c24491a3006202c425286f907962f4c45888bb105221fc2ed81111f66170c15d411181da12540af848917a622ec2ed88b10212199c34d801f0e2e172443f882902be122437c86b50caa468c01880b1094a0aea076c6b502be037408880ed23323882076c0ed1c41044635a815f01ba09bc553834f2332063c79e86550912468c8cc834f00625924553853301620144088843d124a13ac7538ef71f42170c27688e10bb6544c75a41118caa12248d19199069e00c455384950a663bdc0b18319116622c44218829256e002cb6b81108633550c25d85c32012115c3648b7884df037435a815f01da1224018805104de092437c955724fe0b9632a91a3094a175c968869707220d742aa84c908761abcb64426f81ba1ad40af831901da195424491a30a6602c4028826f1dd649fc172843d124a13ac2bd8f1d157a3ffa172c2e50b323c74b5a8ffe8b3322ec2ed88b102d2170c48b81b11e1e0ed4782426f81ba1ad40af831901da195424491a30a6601441e5826f087a24942758fa10af7125427688dd116e4fa47cf426f82be12241e580dd0d6a0c6407680b105ca22ec2ed8f9f1f423e4c1378f8689db12540b485c30b310b96a2084ec8577125429981691596166c126879325321b242bd40ed8caa12248d182e501da0aea18cd27f00621b6caab81272c760c6473580ed1ec606ec7b446db85760c6632a848923463cf4172d26f28ed057e35a80dd02be0b9418c86db154e1cbc70447378922170ca279505087a13ac492472f9bfa112c09493710bce207c45995431c591b6e6a382e582be0d3c17283190d6a057c55386db0e5d1cd601792a5293e08a4b2f46db890a195436d844b092a1cd40b181292652179c29f8bce8e6b125477a8efd026a05a4994944e8e5f0b9418c86b502be2a9c06e8e6b090a195439786db8f0a1b6a397cf431e7604bc9c3931a85cb057c1a782e4880f1774ab242e581ba1ad40af8aa706323624172957f01750b962258da31aea366ca27812b05c90c6618c8e9682bf1ad493f840702be0374704872f1c4a4ccc40f88b30896564a397c15f1a8d101e0af83191c41057e35a927f0e2e057c2038da1092a112c7d98169289e5584994472188961c84459872da89e3eca390c81f263604d47cb440782be1c5c35a96e7094a115c22594411162512c6d1415f8e2e1ad40af840724fe3e7c252805108ae24942758721026e4a0c7d04721894a1cb20afc6b524fe057c7cf83198d6a014422b892509f60a9c06e8481289251dc8ee87150a0e5a5c05d8291063208220afc7170d6a129402880dd0b92115c49284eb0e4204dc9418fa109025124082850102be063cad28efc8e431c846ce472d9b86512ca864721890251240828501018a) (q (ReplayFast.packedGroup 6 0x199c25d88b31172202c46c86450f9e1c7c1e0889711320c1442d85a7046a2f945a980d109e1169e40f866704664daa2bac5030b8e2a42139c39d04e514ae27592828a073d5473f44779e9e170ca8e44719932325c3de8c5287a711442e0937280b3016494382d48797073405f435b8f723262197cc2b182e0cbc62d41dd83ba314c1918c1e8193032401340dd82f203721a7cb31169a2ccc5a5433b8676315461f433b869e0cec1978c28869f30241948c148407015c101961a869b5834612832318850d1638890ae867f11442258d1a86671a241c890d885ef0ccc58196f515f907ae64c8c950f82314a069c1eb01a60bdc60c832b18590cde228844b1a510a861a2833f182907ae1d4966901a505f62e18cf481f7170c2dd8f5881bb52bc02c892480c753341ad404ba2864612002c0050d6901267c680dd1f0d00160258049000a018c32a84a503d6092407d86270f0a004c00b817d017a516c35788630876140cab742038a0610ea0f5c6550092001403181eb00961224902949d04820ad400b969c83d701240be800480c7122490284a5069e195436582472e8e588c7fa861d21e100160088e99009633640318049000a012c22881eb0c2a00a42d741eb89124814299824901665d1c2ba84710e96004caab81270b4e3a6a031c04b19b23a6c02480a7000a0294228963b0912481425282490caa018c25d81eb117210b42a5880b2a663a4c309861d040a190c37785f70f021a5a0f5c049000a58ec05285e500c6029c0258211049219547498205171611dc13880172d922e4caab8353175100160088e99069a01242449205000a0f4c21683cb094a012c32a81ea82e300b49e440638b8e17247a44005809633640248489094a012c32a845102e200d4150852b0b6a049c19b8fb30b0e3becb9a8e250076245c47f8815000a018c10196c4866f05c402482a10caa00d48ea85b5094a14ac228804b069a18641088359017a183c15f81cf039a081419b85bb1d390cde2fb845123262e6c5d48b8b177222e419b8b9304f61b2433f915510163b0435985fa8c3301242da84a5006a14ac24486550166161c0ac460f9d4a3e3470e86851de5179e2678453271105c60248171069a3a5c01685af9d264f246f4417188a212249028533014e091c0b891df2e8e049c2fb85d70e9605042d38f9f1f6617cc7a045a79d025acc6f4447189121954254837f04921b2cba3878108e21874b5493648b33172467e4575894a58ec35e43d389121954254837f085a1b2c12383d28a1f191c96c445d84820d621d6c0572c36142421d41eb84821a8405e80172456073c0db81eb075a13dc2d7863e882b06143d585b087a707ac1d6c69321b253c21acc5b5028202f21a6d73500910a861208048851b172467b41718912136a07cc1771cad03b602b91ff017d01260088e991abe012c66c8049009603b4108817101f202e20d0cef3179a387207cc45100562a9c24283d3069e14cc2a38545051a1b240d082290dea1e14a398f871dee3e847d382052bb6124454985c11e7a22e44588271101621fc07c41a188a200ac1ac81a0851b12141e985450a8e0d3c1d6926d034208a4a45962a83434d4c7d041718096012407680b908a200ac3338655069e05c436481a10f0a0a3411495950bee527c2488574851b1144015917b26c24a9440f84cf092222cc7df82710976550c48f85b91d0206dc2c041a1869e1bd40d041fd9f1a08ac75d41a188a200ac8bd92a5104a12448aa8f8d00de3aec1508fbe82e30d3c25284850caa0eb42fb82db114e0d349b582290d2a143c30e8ff481db12940b882292afe1b2c24296dd03fa03b20b8c4a50caa1b2c146917b103a207c41488b303420d3c0b89619049a1b0430e845c82e311447138a9302e238b20d0c1a1051a2a9c7108ef7179a10520d0c28d2afe1b2c2288aa7094a121432a840b034208a4ba391df0efe17dc30682db09ce17ac44f86c110520934b0c862e83430a34abf8451154e45ec0d0881f1bfa387c459812f0bce38b41a78a931c4d15ee0b4813506c9117625284850caa48148fd860520c511262a3854506b105c60b886050c06418cafc44098f0a51ca1d6c4a50caa55ec8fd4359a4da2aa2146c4a50caa1b2c24295d504ce0f4c30e891f0a8a0f0c7fa91fb04b21c2434a829f0bba03ba024c04b19b23a6c0248d5e835b490414688b0827b44a4b1b404980223a64024813d1d264f146f4413d80921144224804b2e4a12940378271027a02fa024c049094a00ac02586550d9606b41ac8589092216ec22892d9225622cc45888b50452207c4148819127658dc09d83ad2c324a2c12681ff25320ab405b83eb07be54dc9068f92875b19547108dfd0902161c8ef435980923a74b1f8451035a00ac1ac8495258e129417284f71e7a3e9c2ec85c7265e441ca5b435985ca38820d6c6cb094a099c48f929902c21e4c22881ad0b7614d420441ad815a06b49628e80835b114440f88b3228a3a7471e83ad09023e9a024c44d009206b424892c708ba0d646f4445d889a06b4224d2d91166207cb1b88b110fe22e440584910b7614d402b844904e2012c108891f017e05dc30d8ef31e06081407c44498d92531a0d6c04b035a02e21acc44d0056125497593c727da56820d6c04b2e4a1134252806f2a4a3a04138813d80ae247c8ff816106ba) (ReplayFast.packedGroup 6 0xd3e64c90ed29290cfe0028123046a103424885c1067e12ec6a380b904a212e400888b91162367c481887f069d12ee24885c1097222cc40f84bb1c424dac32d822928161bca25dc4910b8212e4458887f105222e448188b3103e004424280b904a241ac48e919b000208a4324940b0d262c6c16685f70dc210f4a4f433f881a1e542e084850f6e3e1c6cc8e1d005e0cfcaa3440d8b823e446d38fa51c5600bcaa38361845208aca458f9a846b001411a83611f7a124c6d18fb3005e171ca5b82b102623aec1958efc86c308d424885c106c2351c712802f296e0ac40988e1f065637f21b0c123069a12442e080b9097222e4458890310fe3a4c12880110b823a641a7c4570dc10d360028ea0846b3e840029007024617147d284b9116221fc414823511650cae11f865b2b3908d64688f87046a3884940923902c2474477b412381660cac0918da30b8200146d38795090a1edc19895c0867f08a4b8195c086570014091848506560cfc0178fbd2b36523219fc48508964254549432b816a0caa198d6db0f5a43b4b23432b9f420cac7d28795092217047c98e211a0600ac9f594b72a8e22e41a4833d0b290cae24287b70f0a537ca72824507be5b6c32b8709194d0b6e8768c98824702d409142b18b8e1b72096cbcd106648e2091c7b7025a048c1d480050c1a0ac422584bb116622e445a881f1142236440c82db1a8e366c65a8da71b463684016928b291a1e543aa863b0f990b6e9b5931b05b608a42fb86910e961f3c15c813b1f661e547db42b99d761e547cd412382461edc00282b90f661eb416782130dd252cc3128ca08573048c3db8005025a329c38f82b108961c4422d85090d0a14ec32d823b23c21c3c81b8291252210ea158c60d200e12e445988d1046b3e4c7d08f9f06c23672091c0050f6e1bd413b812d057218340cc8667046a0ac487987072166487c3c582cb05ae1ba439f873d0c4a0cc4112802103ba0cac091833f06f62ebc28f8b2283bb06640e781dd06f50cc63db87070f161cfc87a82b904521a343458391091a12e4459881f26d60cc41a6851f13410d363908d9a8663073c0ee8d9a856311c428f844b069d08d600287b70dea04b415c871d0c1a401c25c88b31172207c46888d9046a08ec32d82b10e961c1c3e6878b0e7e0cac75d87951fd10ac600287b70dea11c4a5086910d2a147c285870928760d3c2f5843326a908d609381cf0b5e11c464c874b0f2a0ac4800412d800a0cc487683df025a1c7c0e780b50386091413b83210332520c00290ed069a004438f85b90e96112c3888509299e183c38b87190df63a743ca8ca918ba2e1c646863b0c5a0e0c25e8234869b2a3c1a64385975659ac5e5412d8662001412283df21ea02d4859812d049a0bfc16b90cd04ee43b419081990cce0044306837b0a2a147c28581c3039e520c1c291e10e5e2fcc2f9860f299e1a8421986fb097200e430988b91162240c41486a926d21e5471343858e9617dc2eb83ef091a1c6425c88b3103e2344225870486f7314c5f38c99070a0f0444c885b04650cc61988249294253c41f34331881a0cc41bd85ec81eb03d4b8a45ed800a4a742f681d906b618362e085c71f6517b6b8a80f501711036198837b07a602e424084df01ea487cbae43d3800a329c05c87b32db61eb401982cf05921d0c107920d0c8e12ba1bdc481048a52221a7cc7b18961ef463e4331800a0cc411f869129e252cc31187ad194e07340ec834f0aea0d6a198c331047e001434887090c1a1ca42f785ed05960b245c74331800a09141ef86910bee52cc3d68ca7219a0dec05a81cf07a611c2196cc57081a313a195c32b16022f441968bd686570cac1a18331181d0cae58c832b16211cbe54f8ae916522fec5884721965e30ec1968c1e8e3f07ac38f87cb0f8632a238fc1eb18ba1efc62c4719896622cc40f88d111421c14307841286af1cfc1ab878a8e2f183c98f4711989631e43e08c7c8e1f0ab498a8ca08e0b2a3c2d782b11d890f4e2e394e907a634ecb9d85c48df735bca5b86f99dba04c473e45c58b8e17047ff434d968a17145904335869a0cd237ac7b30f5a0b2437187288d43142c28f84348cb311a4b3a45f38d423b3a2ccc5570b31169e22685f285bb069416e455f8dd65a9a1b4c3691eb90f5e25583d681c7005407145478f6e169a23dc4a322cd0c6e2a3831a856b11ec15a44fd8a9613f21d6c4a7075911062478658880b199420243f9890a157a07ac45901e906f60de83f8851f0a3c22043478e0a0d1a370c49d0dc11b6e03c974e85cb0b948f542dd85ba1d82227c44f26dd1b2e22596728d93124ca8446c7800a482a360c2dd2ed51af616e90c483ef11540fb46b3a01a3c9448b8e4e8d43359c0988e7481f703ec75d46898bbe040487b85308997177c26546858dca1ba43c546839d76159c7f54043805a010a297c5790bc914b66dc8f1102623faa1ebc18322fd013e1eb83e90202013a265c1010a5d0cd662d8b21066a30aa262c7430dde1324262852c81c7132c07146559ba63ff415d901881c7038c27f440788ae101a323c05108ae42aa321c5a700c518fe31f8e491ec6058c78e463f84aa383c0b28e008c37014422b827528d9186622b805886b732541ad8c968c1f00b40178cae8bf712949f945af9a4a24ec6e145a78b9a3e042e08f74846b)))) (q (q (ReplayFast.packedGroup 6 0x18fa1ddc2470c4e054c1d7d2c92bcd0dc63ca85c10f6e35346c68169297e36dc1dc840d06d24a742b98b7686d32e1c2d18c5c867f023c242800500c2566c2d3419f890a5952061c0410b8201243db80050bca030c19f8e8106a20c847588795193210343d991e3253a1eb4876819e86a30fcc23e8c52867f17043db8e81067e0c160538d6e856317043db82b11b563d2c7e584890f2a32642069703049211f2158c5c10f6e0ac4182833f8f2a0c2664c840d0f66478c94e87ad21da0ee40cfc3af074a30ec3959759033e2e02182c0a71b8d0ac63db8f671b1a1e5424482472e063262061c5c10f6e0d4415880c2833f05940cf830900222b5c44385110a3a0c1464490ff1905030e7588f470b820cfc05880c319d10cfe24885c1097222c441488b311a2298c5308dd91aae0cfc55e856502d22b2c1228d850c9251e21a8c5c10f6e3b2c3ca8c990f66478c3d69425074a1b8c3748b810c7e556c010855e867f376454b8dbc818712448af88b1105251746fc404189221704024800501860cfc1a880411d62004425c814d1d510106017808f0922170400280ab0082577c740817309720da409a814d06e234721bec4b9029b129c02b8795092217041dd4041805e12440a68369296e04d40208371ab2e169a0a6c02f19f611340a68425293d0d4619f80c30922170400283511f961e5400884b91f8a22c402b84a706f90d4624885c100921edc00280ab1d961e54aef8e81097222cc458881f10fe0ef41e08057094e0d441b893bc87833f84691813512750ef6aef8485000a0914b8183c119310eee458837d86a24ef443f8371849a184c48f934308750cfe061848500fa12442e080490f6e001419f8371005e3a040b984b91166207c9b582292e0602ec1b4934106f312442e084b9116221fc41480110f2a1edcb4d816927ba01145c38acb0b361674ba2940f04a614e42788c5d119a0ef44404369848a00bc25c94b71166049c450836886e3030c24885c1009252fc79e84b91176176c6f7857b1d690cfe0028ecb1d6200bc24885c1000a0cfc25c94b71166049c40f88a126d608a41b88369a9ca506caf3433f805e3864aa3822908960ff4a4f42d1903e4c6a061c5c100921edc00285e501860ac63ca82af99324a7487680d18dea5d62061c4910b82012400280d1056200bc1578fd701863d4a157c02f0922170474894b706d204dc09482ae85633d9c7e59001015604dc693802b296d0abea688f2e81a3012400280d1000a112c74895251db903462488f671c9640049db8169026e4ca2024c0d1009202946b5804905620abc002843f015a034475d85491d5a08ac00882d109260e1c253842b1fed0b462a09016855f0ac406882d1055e35aa168c0d10092001419f8ebb05a20edc11580111f424dac412881f22aa22cc141824d290e3cd480b812f00ae129c5ae91e516410b4675d83bb05a20de41be80ab1f190df60568d1686f3113496e88b306f2207c097893a867f52fc158c049014a03446b580050092034419f837d08de3aec15894e9015a3f4c1158b2b015234d2158c02f0b8e1d5409d82b108be476a237c04915420cfa1bec0a51b863ffc1958ebb015a3f249fd912906f90eee0568fc886fb401ca348ffe86f302b4784433f81a2012419f80a51ad50cfe0688ec7067e124c5e988b3103e3b6498e8e78867f001477142d1815a3f6a127c45b26aa31f48f1929d21da30c2068c34d0f2a01243db80050b820cfc12783790f66478c3d6942505a20df40c086eb0e56247c27f85df01a10d4625380570b8212743ca88b911624ef4481887f0c26466c21d846506a1093e237833f069a01243db800506f21ecc8f196db21da50940548181123e13bc2e0879500224eac69588b911b2500ca378d1c81a31edc2068c3b17fa2e0464483b70776093c06890e289df1274016844d293e17dc32c914c86f311bc1a685c10f2a012427780a90f2a170464c83790a130044682437986f24eaa277cc99093a0174226915f18fa0de422d446f80921edc002846f0f6650940c0891f097700447ce446f869a01242e08795193200449d583c19f3a0de69de861307590d3eb818bee86930d2419e87ce867f01240568e9283fb08ac75f414d889a44b2091c22b0975012e3d9942528dd0126091800503fa01240578fbd1f1a389c7d096171a1101260fe87b7000a17041a68795029a52fc024804b1c3e0edc2ef840c809752fc057814f09221704128812d097222e4458915510524a049138161067e0edc1418ced0452012a19fc0af029e33bc120804a825b4dfc8d840498246387409181fd025a02bc67f802d089a13bc024412d82461edc0fe814d015e053c1a687950b8212240028d11025a3c14120834f2286070c8c2414d869a1e542e081fd0f6e048c002833f078205343ca84910b8212241bc84b91172236428483b708de1f3a284ce3f09d202bc2fb8a9519950de62e08e4706f238ea0a6c48904920534b818c9917de076413d8c5c87831e5424885c10f6e09440a684b9117222c446c882923620f04a0180af1a0d0f060578d0086f34edc4579402829b1224124814d2e0632645f78bff03b20de462e96d504fe2f2a19fc1231d2508d61e08897107603c20fec33f1b46048c11a833f000a3ef47c68e2704a23e84a5f8ebb03fa0edc25dceef26d5103664c929d18a5) (ReplayFast.packedGroup 6 0xbe40448c8482430104002805309021edc15c87b323c65b6c94e9703059e0b243478089252e083c05783350aa22eac5e387c7179103d602087b701a2177c02084810f6e0014a6481dd05721ecc8f1929d0f5a50942b982cf05920f4c3a180a9123e08348439297039e53bc19a852d15ed012e00285c1069a1e5410980410f6e012c01a86532c921792025c0050b820d343ca8213009201043db804b01a317948cc80be8097004400285c1069a1e54109804109021edc0ee804b0571027e3db821301a21e4c07a835a80a7145428f93888093012402985c10082120420587b7000a0d343ca82130bca155c8cc84e1024243b42b78579190e07145a4809f19521bdc0f58363184e0b7c26a88c310220acc1a1828883d700143db90ed008212040f5828984760d3a0f5cc5d067a3a52090c0410f6e17948cc8481000a04843d991e32db64a74b8182cf05921a3c1239087252e02dc1d695df1d020cbc7ca412180821edc240800519560abc0908ca6813f120487a828903d602dc34583ef013e0ab2090c29f2911012609087950b820122157c40b219a148c28a851f0a1607746138add190e31f464684470dfe1362109c7b7055d012613b87b7000a012410990ed0bbe08d60ec8c5d039e2d243db823506720c9c6138c450e260d5a109c005009202d4008804109021edc0ee82b90f665b6c16782130d1e421c05682f9095e114c59f42b983b2329a0eec6f5219a148c28a851f03d6142c6138add190e31f4a038c8d1796017c35e40498f6e012416d81dc83d7145428f841a81a31edc0684121847604820eec7b7053e034606884708243010402985c1000a04842ef84810f6e5c0c174877f04ee199c5f38c99240e180c0ee8363039a307c5978343057107763db81eb219a1ca48319451234a0b2416b970703b90486002804100a602cc24087b72e0635bc90384810b82066417487b705c21d2c19990d9038611cc39f833f024e0484a7642e184ee1edc3338be7240e436439f8c3b2d920a541488c5317720c94170837a85d31204a4440538b82199c020848108161edc0028321048a5c0c1b280530f2a01242f285570f0a537ca7284e129e232ac30295e706aa321c37e8ca7092e0d4c6138c450e621d8c493887311220d1c2698add097a1434646405386ca010424087b7000a0914b8182ff0f0a537ca72824929e25284302919909c2579c174815306aa329c1e683d9052a02dc90f805329622cd21aac50b0a3e487c26680152ec50bfe1b2804109021edc00282452e0617942e082450f6e0bfc1ec829506d20d6c1aa96c886d35c5485986050d210bfe2e08c990f6e314c23881eb0f7a1e0439482ff15ae3d1c7db81a509e50d960208005069a09dc19084810f6e0914b8183df0f2a1704024823598ba06640ea81c315ba2e1c1718383019a08d21b0c331067f13cc7db43318df235ba196c13502e50c26016830882e700bc0b94309889a527a158d67d263509262428785048a537ca7885608083010474e419f8896319a0cdc241013b05242a48f61228602f43c8809d07cd059627586130871030e0b4945d105e0d92024c7b7081a32641d490ed284a5d641e382ac808301243db8005008209dc061848905620efc0b287950612179412483f30335059602082b10022030c13b85c100921edc002832d02ca067c76a84a70912196c12083ed0d29067e0cf835082cb010415883bf018609dc2e080490f6e00142f2835118a62ab447b8b351702059473e432d80820ac41df80c304ee17040248005017a00c49da88bb0bb615dc0b48df885f35b6c3d6874306fd0ac60248e80849f22e4458890310fe1b820cdcc5d04825c0a061c04104ee01243db80050186121474083bf0336093c3ca94bf07e60cc462e424fa76a22ec2ed88b3103e09dc1df80bb002212142e087b7000a093c6e884a7056252fc1f98dbd2a2602fc6c284570a924d44625837f0a16140419696db0cfa329a158c7b7081a0d4462987930f0a3c4c1ad8d8505f205941fa83971701093e1b0936a833701240208277000a3a0405d8ecb00224ed40a68f9c818701243db80050bca3a049da830911661e5440f8ecb1ade4ccc76e404180921edc0028041018612140cd824f1d020cfc3ca824905610cfe0028eb085633a941f9847d18ba1ecc8f196db21da0b243479297065d093e0028db5017612442e08011097205346d6419b8336029c024804101860ac40cd8e8101560da419f95df06e200143ca80ab092217043db84b9029a093a1b8c4910b820df46dc4369a9ca17dc2d38cae8337030c24280490f6e00141b880b1048e5c0c1d787951d0209241bc83b906d231740b2816922062b740cd8b49029237921bcc3791bd90ebe05884910b823a4425c88b1105237e4a2e8ce886e3030c0208049000a35bca5f8e8104760dc2197c3b9065d0c262e087b706110dc624287b70f2a17040029703092212e445c88d906f2352c1dc975f0f9d0ac606180410b8201243db80051d961e541b88dab1e960eec158824907e611f462e91e30ae62ddca8081651e090926313815304920eba1ddcf4b000a38bc0b483bb07e611f41a88b770ae60da21ddc15304923d8405e4371800a010476583712bbe029c24885c106fa36fa1b8c005009201040618ecb0f2a12143db8371048e5c0c74383bb1d6a0ee41b48161287a)) (q (ReplayFast.packedGroup 6 0x234400885c3045903fe11e88f70b6a049c07f86b2834f01cc01a926100e6120c04b947728921c5422a8121034e18242f595770a0214146338c930c6632520d3c0af0b76170c7a0409780e6048404b81a7233a0a9474080111a0a4ed445c91550b8600d4108820517724e949ff85dd1d810a962fb84830922053c2da82290422004415284b92b9a22cc89386770e960ab46998d310bc25d32156c011040a2ee42f08fb0854b12442dc944501cb053c2da8229087a106425b886b01c9069e0908073012e00441568d0504223a042e193b5116a206445c9155002208145dc93a5054a02f40f5909d1f2a120c47b81a70aaa172a156c011024201cc04b8687037a16ec9db88b311a2449c116c08d1f2906f60088fa88007000c0038564834f069c102845128ad069e00884511daa3b3c1798e74812f01cc01a9261012d03969c0918f0b01025e04b80bd00e603940904023845a008a072c68708a641049c485f7099e069c2dd80e50eb2472446a816681cb08442a880e51d81069e10882ac812f0acc039408da39259643084073837a1a9c046803324c201cc0de8da080e701cc05d81210a6a16ec046845500a206f424880972c3613ac30993b7116221fc0d384431b4d06f60088e99011a00cc930812100e63a6c117849128d63a02039c121011a01cc16f86a680e702a416f805d0922040403984b9116220a4164822d26be36a40de8d46859300cc32381ff092212e445c915505020a1c1c088b110fe04048cc819900ba0b841648da085c3178c6b842c995ae2f9c171824b06420f1485a8897290a20ecb8740738066191c080919908aa0b7c24885b90b7645046ed807305920fa417d872709ea14c4401880123d20a9c1a241bd87c6178c6298ad704f642d456540738152102c0398079233200cc32381ff037a376432584a104a2003414092a110d2162c23342df80223a6411780330922191c0ff82df09724cb445988b91162000440f91551052020c143812707523a8c05485e321f205840488de885bf16ec08542d7a33237ca046c08d017d05f62dd817c811b02346d4808d024233ac24882d685b74d4497d891e811b048416d82110bc6004404684e120a6092c9af910f171902360088491011a10f425b88b3103e0b7c117917b1a090b7e1088dcb0a525c5a16dc12108a6178c10882db28a21384554905304964d7c5c680b9040a14a4b0d8f15221a45d458042db88a6178c10882db055b5b141568bb085b716ec3588bb8811b124400882db002216ec0468c6685b734ac6e582d7845e581a156c45119c50a4e2288cce83d3200c0f48800804f014426384c30606009a02cc72700b108d68b59564842755949a893ad09ea45aa0f9c13b20f20a4a036c5e10efa01b20f5c6e72cf5079617d81f2838b129c02b93512c364cdc28085070bd6071410c41d98906115401a82a703a106a635c843a834f127443f88ad22f9067681781e500e9038e01080e282433ab409081a9033a40140d38d3c833b06a409082ad0339075601e803f0702234a0d4c12104220ab40f78453046a2ec2090c121015e3b8400881a903aa0fdc22b8b8483ab37348f88ff683530484057812103523eea092c13b024906f622c84a50cc20a9c2fd9169130645820d4c0330152040422c8e2703de191c0ff80511b463efc4b985e31f7a129413a8925054e45a410784f509f61c9c1f4842f23da2002090c1211dc1069e476802d27923982090c1d91e86048410980bc833b0fdc10882d7177d048609081d901460fdc16b82db03aa07ac5f48089167206740d381a917062b6c0de8c5683ab0b5c0ea42db85ae323c0ea85dd1f7d07560ea845718da112c7248fff192239247ff851b157a3c7216bc5fd1f41076609081d9017a04840088fab0567114c157d0412712586c2f591bc855b01bc68441d99d02466415681d90b9246647d941d98146116482085f7233246ec24196390cc60a9c2f585ef03b255dcae68507045248ccb4b42ad8146075214fc5010a0e2b5a090cee102420a7caa78dc2853f04848f88ec68513115c3be840707ba0f442fd4121824202fa13fd71b155108d62288d08824300cc8cc8f431b463ecc11785c90241084e4768ec6841b1a1c75d41ef80223b420f5c229045a448475d41dd84a253120ecce632046125455e963d0a363cd20eace810882004480690151ca258f475d8abd11ee3c9a0e2c3910a021fe43a084c506fd048609b940128d6209440f845f08c244ec459934b267503d6252806707350346017822f2a3e4e62026c55d082d012e28a82b88093012c02087b701ea0124026868b0b6a073c297404d806a108c2899040809303d43db80490082034407a8011000a1edc02590ed009201042408199009a0d343ca81d903aa070c62e8add170e03342ef8235024207741db863519520bac6134121800a1edc87681d918ba01042408235042207741db8551070901360cc80f5002200143db804b21da1d2c024804109020c843c2876f02421e540ee8235195207640ea81c318ba2b745c380cd05d6309c1b6834f04f609fc5ff838503de0132090c011090200141b0805301723ebc1d68057094e114c07684352112140420d40f5800a170410987951d41014e26f926d019d012e00285c1069a1e541098049008212043db8011009603d409083f30bca13840298ca72e06) (q (ReplayFast.packedGroup 6 0x32ec10a8451040a26cca8340e9988e03a2086ca632bf903a66bd853d00f625d4228950680b305c400d807301a2038c09080090bc212440748127011610f41e581b726aa129cb0d891f03f207a4136805881d33714623824b1601006e07180d102e201cc766953d003615240a2817529de17840088177063a0c5c72b87b51d86129c77483e91ff6076a071c00901a201cc6b28cdf278a37ba00cc2712a8222fa004c009014600240688073024202a42488e810b863674b49932c8013038c018817127fe00440b880e3015e121c0688073024201ac00c818f0c7e2d4c0448ae9018e03a40048e0f1c7604ac700400980d602bc2488009097222c445d88290bb64a047b38f2120fa3fa2004c0af0b860022074c661094a468c1fb85331706040cb5d85c3276a06fc45840c79d023f840958f18803300440718171015e03440398121021a00647b48e4d02f6402a00cc03127fa15240a491a9003202bc0f28d2f032a0e941ce83a1257e089c06380e90eea442c38587fa83cb004401893fd0a92052408684872a021e4418e8317043a006c063837f095e17740f24255a502164c36d41e5806205242a484870b061dd422b83f70dde17d430f843101fa079403a410d8cc2527476140e381a205c403981210176038c0868fa702a217843be83e300da1ffc0e0d1e304360dda086c0e300223e9c1448ec281c73674125806b00ba038c0868be70bc23e9a086ceb500d627344e58491188e020c5808825103a06dc0e681c722762d4c5ee8ab50b1616441c183b1261e20d45f788370c9a41144418bd706520c2c33b816d0205038e125806b01c62d4c0e08ecd00d6092c5ee8f93028a0cd458040d191da03446fb80d1060603447e1812101a205c408682a508ae17740cf85c31e8905ee2e1817a821b3f0c057849108963694017842b263e55742d040d181a20434476807304220fdc2fe8bbf040a331a068c121021a124406885fd0612343a068c07302e20344086848711da0fdc17980bd0bfa08445df80f50afe069612886ca821b23b40868dfb021a03440b8812111da06942e180110bba067c22b8df0834b02bc6f3410d821a034405781210922599c7a4410d824205c406880af0bba12442fe844b17a64d6445988b100022284414840f0122133c9668254821300ecb4d40d1aa9e034447691f11a8503660088d4e81a30484476817100e6592c08480d1034a0cf40688491021a03645a981c1056d03660688151021a177c24882bd06ce1604267844b01b10af619e8491056f0adc3a582d8856f177c0a890f9226604342488581099e138c06c82bd087a0ddc18694310e52132a0d2c06d0efa414c0a88199020214141fb85fd04362b6c6458ca3167231c461140d184960344760935f021a2d4c89981b703820adc5808bdd06722f42086c16d23e2361a068d35f02022ad40868b53226606dc0e08b0117ba0adc19a8bd105ba358c30086ff01a104360808ab50bc22f9c02e816102de16445f7904517ae04340e68bdd216a0ca419181a4821b040455a8be7160243e41f490e5056e2fac0868bd082130424193433d845e36a2084c10923e236a2084c06d0efa051408481990aae04041fb85fd0436328c56d8b390d82308a193c14504964d7c58080e316a607045ee833d1d820d04193833917da2f5c89b8bd0867b092c9af8bdd16024d7c19a91f11b350cd61a08339034b2fb45e88775057d038e0b094ff01c621e45f785910bbe2f9a071c16129fe46140a285e117ce163c2c88be517de038c1cf91e321f2115c1f485fa82e301cc0d281711d910b868d892bb275505c60d28edb11da069409082e1066a37dc2dd817102d25a2c673417182e233e219ac1a50ad60b8409081a5054a115c2488bd311623a3ca2584a50b763b940bdc17b27550cce74792c31ad90b8647681a505c237dc181c17119cd0bee9fd90b485c3069409082a508ae16ec7e185e3033d069603982e1034a3e7a156c24d1c09069609082e100e60ab418182fb276e22d440c88b922aa22cc2dd821107ee340c10289b113662efc5dc80bd26725aec3358669171a0a1c2798089034a2acc03285210a1a4d449aa42fb814638849db88b10a6a124436d82fb1f4a115c9db88b1094a512c79e42fb8022124474082fb065f58f47ca430385c201cc1568303015e0c9610883f71a0608145df80a502050c0e17082ad015e048403993b7116214d424886db105216ec1088fa507ee198425d84a51a06081401d8bbf177226cc049945f049a19a43618fa70fae2f2217fc4912ccd0b86090849105c20bfca948d0685ff0b844768121055a12440578e252cce3d02170c2e12db20b8409080730b760fdc2fe8c8f152a178c68742f387ee17f49aa845b18d90b8609088ed00e60ab417082df05e50bee740801111ee388c0088abd1df10bce7408011092258f41fb85fd05d623dc0c78b8302d2388a175c0111f290b8605782ad855a01cc17084ba85d300446df42e1855a0b268f886a6855b0b24156807305bf115c1fb8b6a859301cc74b42adac9601cc6ce812100e6124415685bb1f3d0ab6996802b1a050a960088ed2845b16ec2e18f7680e701cc74f41a780a2249415384f5046903fe228809788a6178c6334073812e46640d3809700e604848dd80a3099e02bc74093b5002222cc45888d101fe3ea49da88b3224e) (ReplayFast.packedGroup 6 0x6600c80e9a4fe1ad2072c3db079e0b52064c43527aa032200cc0af0031011624a95a28033002c00c80451d4502168fe8394808b02a400280450d4e001425780cf0c0a180c24084df2332004408286ef243e17cc3b386950452020c40e881f0d6622cc9db8faa808b116408085e300665d8c06786050c06137c054969700a251ec21c93d309f6141423a86ef0ece200c3fc828f22ca478cacf40199d46006400580450202178c04294db01d2133c6b280052b8a17dc225840f211e22d45e940858bc635946b58457033e16ec6d040458016006408085e3008a0214242877929b617dc07484cf09ba138c90f86950452105c75340859d4e178c75684570896319c2dd8eaa808b002c2f18005010a002c00c81010bc600140cc80e50aae12143bc94db292a02a42fb80e9099e1374271921f0d2a08a420b9007188e020c412881d103e455441488b31d964eac96e80f503a63c742e7825120d64a040b588e505063f9c0228383114503d66f78083103a20a4412890304a24a049e185910c6e1aa2074c779090a115c2be853108e6151439193d30bd60f0a072c5e30032002c07280f501d23e8207ac35f1d8903a6080805d1f3e16ec9db8ad7165e22cc0e681b7103e314c17d8b8081cb115c00280e5092603a42498457033e10ac2dd86d481cb3b8c248819f085616ec1158ff2810b0f8c3bd88030ffe1c8c8f1823f24361a4200cc019010a00446e94085801600140088ffd0caa2b0c80f8a3b25ba0caca5f88b31e564cf480940198976002c00c877b0bc60f8c40187270e4600143ff91e3113a2b340938bd90d4d006625d80190d4e178c002889d0896021200cc0730d4e001444e802f0022006407285bb01d31bc475d40e5823a52da00cc6f11fd5002e004800b1d5d0036008803524c23aa2005c00b00320394004801105663aa2005c01901ca01a400481210016004401a9261233251147188e81253e5a8a005c0091d5600246f580e5003204840048069001603a405e80e500320484004809503b2003475240e9817a11dc2299389099e41042fb81d91ea60346ae680d10acd002e0088e311d02025475288f704ba3c1c21e96032712002c23c40e580123a9c4768121001201a474182ff1bd50036b4d800d0a6a16ec03c95fd157a3c3204bd44b2bfd025624f85bf0a6a4e8404a88cf0c965a1a04ac1690a6a4e8409c88cf11ae20a443f96870bb648fc9ee80950b3619340d88045261a0e3c1d94069803200247598121012e01a2071d2d91166449c46885bb0a6a15a42878127099e16d49c0822910f9034611496ac812f00d42f1809701a249847c540d1892200447e684e1288a03949c040978b7601cc07f8096818f1bb432e409788a64e24241904109ca07140578cc900f2114c9c490410b7614d42f1810d1a32025c10891bd1772187431b8c9280db053cb98406980d204840048f8719fe01ae248952880d302bc00c4059888a112c7e240198012358400c80bf0032048400480bb0d8a46647558e83000704dc2e1849128d652dc279866d0005006603480590242124400c80091d6601b40358daf0b76031c6d5845300da36bc2dd85350bc60f8c05c821314c20342063c44f196d01b6829806d00364cdc02b80b880d7002403480590242006403584531d563acc1f185e30172084c063406b8012016436280b880d300240394059824200640048eb300d201ac02c9199015211546d78d490a6a16ec03c83e30bc6069c068ca632bfa36d202cc0691b5623b46a4807900a20f8c2f18457034e36d432580d120a6016403640d19b560fec6d7844b2bc901ae09080091d66006403480111b5901a60359199003601b4829806900a24cda035c06b00e611541f185e3034e3e2c063c0770a6a16ec0868eb080e70044754406b80d201dc1f184910bc6115c0d395491f963f1c29a85bb021901a600884912a923f1202cd337003711a423983928033002475981210036006403480bf1d4a46646d580591e9501a6034801900d63664039847f0bc213842298aa9063602e4b0d85eb221a038c0e3821880e73e1400884912c0e344a035c4911b5634447c2960680d318ac00c4059a972009200ccd611d4a0064755401b801204846b084912a9100667c285350b7607ca004c07301a23b24068817100e6048400c801b00123b3479e93b51166170c248823d0efa01a42ee853314c2298c64b8be70cda119a004c01b001201cc068812102e2006405e805900d63da47918ec10b86167c9da406b9d02170c063806b0bba02245f340c7890e4ed445d85db116221fc2e18011092217740718a61165e031c2538057022614cca63810d1fd2544c79040e38bba0bc202cc01b00320024068817100e63b3405e85490022121c7ce84a7022653f200dc17100320344039801b1f4e17843be83e30ffe121c1c9814f047a019c8f18fec803701cc0688fa700e60024068817100320044243806b1a06006c07a8f9c80370c948e18fa48033002405f812109220024068817100e6038c00c80591a523724015822f003501663be85e107c61ffc036905302a20704008851904263b0a00cc1210922002406880731b8a00646948dc90056006e19b92a48033006c03980d101c6048400481710bc2016465d8d7b00f614f400c8dc701d200446df8057094e4794134826d1b8e04ac1e591e88257))))) (q (q (q (ReplayFast.packedGroup 6 0x12624885bb2909007e74b801f1bd1011e76080491d75007e00f80c7005600ec24a819908a24fc4702804711624f1c4148201040e02440b780708327114401584950b8e06b48a24047805600ec24a845127e2381445988b125d64f1c40f8829040258dc048838d019a011a00fc01f1abd04762dd92d9145204720bac45304ea12942ec84f7236a105430e92bd0446510a06bc02b0076125422893f122de035c97540c7803e031c6af8175005600ec24a845127e238148b788b125d6081c100882901220e34066885c82eb12542f840c7803e031c6a381752c6d031e0638d57009e3862063c0c71a8a013c73540c78aae031c1908d471c26064a063c557032e031ca3e8e12832f031c0c9c93b02eb207c45996af1c11031ea3e8d4a803f02cc00f40c38906114c820938903d61c548de80c3018d007e00f81752c023a020c7c453272641040bcd1b500b6421a0bacde7002237c42e496af116623442f3950a8187114c9c49041090646d4216964c803f030c00f8e9102e30014747401f82e200ec24184512d42007a0b8cdf9000a37da098ce17000a3862061ce6d09065ccc00881311d0237c475b80c31daa0e6476840c38272030c04a41319d0204c4b998ebf090605c208cc2392dba136c08c839a82e308e433096dd09b604648d1415d8a9e128c93841318b925abc45988d1224e181a092c5352d0d047699c88b2820b08ecb644101a7e23882077c82911625c0206bc28b1161034e3ac8fdc8153082c49d404fa58a207c0dc404d891208fc32d84e90d2e1dec0b54019803205ac02780d30da61dec026848107c600cc05486b481a7013c00c816b01ae1ad2054c05108aa5aac0ce94770d02180c2f1927f0c8e0dd481b91e319e255da027c0a9009d02be2dd8314809f01348cc804d01a611540278ea5006600640b580af0da61204b5594770d02180c33c867f0c6a178c323927f206e0492057c01902d60134069800508aa09d402884a5124a13ec8b280330c8e178c08091690d5e1ab4057820f0e4e14c43fe84e50f1e24da069c04f00e5033e251838a80a7426423281f2809f01348cc8459006600640b58105015e191c93f80ef000a033cbb1805303ee18d4340867f28f6133cabb8505009e034c6dd8ebb0ace049c5d7923300424822069c5e30239013e74a85e30456034c0278869103e4fec74d40ef809a041422c801902d61b4c13a80cb094a13ec8b491650d5e12948b4845904ea466405780330c8e178c080824b041e1c9c29880ef09ca1e3c6794125aaee141408ec0d307d20a3c83240d38ffa478c0694105820a02bc3534105809a116400c816b233200cc03e8011023a033cbb18053059a18d434086790cfe06f408287a102623e52082c45900665d8c2678005233212bc0828125175e1a0a098c5e327f604ec4129155009e1ff428285b1036e2aaa027c3a92296013a092c63500a646640828baf02ba0bdc3a3920c823b01340088eb700223b4c09280112ba50136054804c80b3123c722404d809a01640578d6080b3013402c8ea681ab124c71c4059803205ac02680d500b204c40bc811c8263112c70e802f2ad2319432d8192823b05c4369405981aa00bc00c816b009a01640989053099e104484788b526ce0472098c02f002238c4166956881ab013406a802f003205ac0ba86d30ef6196c11f844b1c3a4d9c24a88b3293e207c2fb807f0d2e3e2c09893451de505d602680730032035c0b540d5809a3a94017844b1c3a55a49b386d5116604ec168404589220112026c0a91d2e013406a416da6464822026c04d02da063c32d8175003205ac0bc802f0896064c71586f32a95064e01784952ad2527c11485f70d8d063e0b6865b009a0044017818f04520b3436394ad089617dc220949e831f0044017901d1c4505b60ba816c82f3178422b84850ef205442d5801b2ca6037a0bac019009a001435a816b02e302bc06b824b0bc2129433080cb08ae0a9c27d827527a6459435686af0442005c323820f05fa1a243b487fc809b02bc054804c822b49fc6e140f5892a4edc29a86db1161013674b8e9b1abe013400280f51bd2125435a927f08ae2f4c4588e9d2b6204547364121a0ae4a0207ac70d1bd101361fb80190da605ac3db801100ba04042f1804d06420f8c06b8fad01ea0a9206bc4a508ae4f4c35686af0241013606b804d26d649fc412881f227622cc9db8ebb25263b820b6c6d300310306115954a809b0bac00880c10d4e0a94258802f009a4cb208ad1d10c4604540bc847328124f4a0b5c6d9000a1b5a090c05108ae249427d827522ca178c27a84a510c60a9c8b580ef0e461c9c3778619061e0e9c10d81b706ed03d62fe8417099e41443a5804d15aa314485a8b27036e2dfa026c5fd009a414200cc0f50d6a006493f80491d3903d607a8e9e81ff171c2e0902081eb02bc749801901ea00cc0548459233204846a38da1092a171c3a881a328d20044114935f1162367c93f8da301fe14d427982a7094a19840df812703a205b49938d74828b12542488d52824303d48cc84590152006474d822f032e068a07ac0af01ea3abc07a8ea701ea358400c955f024104ae2fe94c282435844017844b0c52423c45a8a93032649fc08ec0111c6103d607a8e9e8227094412740f581ea3a5a07fd5c51b46369c2e08251049e12e207ac2df0591) (ReplayFast.packedGroup 6 0x4eec59783311d5a0534b8040e38aae4f7c3c68c97039e2d1a06ac06928aa129c02b91ff0cce1b4c2ab800b0f6e171c3a8942501aa1e34253805723fe07b42a98787238a1b9498a40d5894e015c64b86a1057101a603480d51b663f7c09e8f0a81ab515406a40d78902196c11f95d92d6e4a3435540d5894e155c229961b26a24f5427a80c5abb21bb42aa93150e8e079a034ceaf154201a203dc6b921121aea034c4a700ae47fc229961b26a24c5484480c503f213ec282850704221b949ab82bf0dae45941808e5e809f003c0348deb017a013c03d80050aae030a049c2e7179901ee0278175000a00ec25280350906114c0cf904127121c548de84630cba197c30e853309d63e3424a85bb276e024c4584069801e02f400780d5009e035c07180691bfe05d403d8e351c7238dc32586d3001611443db87510f2a579454290ed150101a671b8e3906b208a40dc836f0da601a2071c04f006a194c22e8dff01c606c471a40e3806a194c752813308a2179c05740d7801e013c06b81bf02ea038c36980791e12065c0058fd91fb614dc2da85c7039e0432071c6d30b12038c00585b5024e06ec73741bf801e035c02783590372065e11486d301c6065a0dcc1410906519410e8a9a832f3f647ed836f0015038e3698589001611440cb8fdf0ea2038a0cbc22906de3e3a06bc04f006a194c75280d71de6065c7c681b18482069a0cbc13308a219ba06bc45d009f065c6b080d7009e382a06bc4950be2035a0cbcd610332035c70e4093905221fc0498597049a548a06ac49501a9025609c81970129007e414801e83270044698415d894e0574ac6400f801e33620c2c13f1d0105d60ba8184824b00e49c9401f82d2007c09240c788a6031a08ec14307be08dc188819306e61c4c08e416d8b76339208ec7870cca05b2063c65b0622188c112847303c609f2038c65b2b59007e34f8aca801f3a5c00f811d014e3a5c00f811d0d6a003c038813f015a114c9a884eb2c3651540e08161018e068e2dd8e8c818f4eac4588e8d10fe012204dd109009101c6056869b0aae01c441e809b1ada24ec40e887f0aae1a6c04d845326a213aca2a958d02c20124770409b88a64d4427d961b28aa129c12281bf08a6586c418891f04ca06c2038c0ad08a64d4427a9455094e155c03885c70b9216ec0318f7d02de569a038c1b9015a114c9a884f528aa129c24981a32b1a026c03880c71dc106e6056845326a213d4a2a84a70926571c6b681a3890209140b7841b099e485425c920d0d2e22cc29984c081f7068ca698190818b12049ca400f8926155c0dc864b027e114ca2a961b038202b4062800f2756571c07d802b22c5003e45988b1103e003a0e0c613123e0934a62890311725c02007c1610aae24ec00783a31cd613cca8a41b98aae02b4229945526a213ac062958d02c206e4b8088b31162207c43f893b009237720dfc191059e1894afa86ed241906e6253815c82df1204302816e8363120484395f50d25068e16980e108761894afa85a482bb53548e995d882b3535408d95d8823b1ad408e81a302b2090c2da812708a641049c484cf0d3605e40d64159823a02cc0ae80350906155c0ac925e82bb1ad408e81a3006a120c92f812708a64e240ae84cf035b159c6fa41a38d6a04740d681a282f3114c0bc9392835b090c229904127121394b2182ad2e31068e35a811d035a02cc2299389099e41042fb803b006a120c249855724be049c0ac8567036217249f488b311622344893882909f249ec0488ebb03463b020d8c4532712139482084832c8651947a141ad81663a7c01a848324be049c2299389099e00ec0d581ad24d63a720d6d389099e124c22880af1e85069e01a865b23aa120c251920d0716152c83882b483470584ac4411d823a357a0cfc45329ad047608e97011166207c49d813b1d29047608e80b68327050ca7c411d8326192c35a869b08a606140cf81a71aa6114411b85bb25b2068c6ac85e3144e04720d3c64b0cce1a6c6b580790aca114408e8eed1461067e34d86b5030a114c0d38df500ee192c1ef819906421a6c2dd8565276e22cc893845104ae067a0c2c45309464e4c27b85d9236a004c02d90870c4a107c374846d234216b40c287af2ac64af48ad41a78332035a0d1c8b9120622cc89388d10c9616f4aeb919b099e17dc126842083271ad422981931b4a351c249803b2e0222c432d83188327114c0cc84930d36068c122819327d622cc40f96371bca196c1888623044a11cc9ea41938356114c24081a70cb60dac0c98fbe8357120417241a789264edc45888291246093432d82ee834737dc24993ed007602440b08923049a114c34d81a31f76128c27b85d927aa44e4adc41a38076124c9f6802b0b76072caa382291dfe00aca5b812728c637da0cfc66708020ffc5188a29141a1b443f587b7146e0b043a790fa82df487c2c3413d827a5c0200fce97003e02b40cf816f060a3a44a2a8ee3258a207c4598451289d067e74b801f015a05bc0d1819f014e51546d1419f833e12442e4826708a60b6c46e81aa833f029c0cf94551b25068e02794551e86067e229935109d6099c48f81610092237445b969082df007c0b78011014e367a0cbc75109e505be00f80ad009e3a020afc0051f75031e2dd8491103a207c43f88b302be0b6a038c02b0665)) (q (ReplayFast.packedGroup 6 0x40625d81c51c423e7c22896fb0202177c24a829709ee24040bf8f9905aa0f949ed413d827a3cf20e2c0051f450406ae78fa1020251f4458953b1ded065e00a800f016e3a6c35a85df000a12942298aa9032e49820d8c00f002a36740d88d690d4e11fc133891f0383498400b82670b9655e48c381f5240506fe23f81bb8a92172a0d8c6a71b4206c4b208d43007611440dccda32d4236220d8c4a51b42001493084531552177c0cbc01310c6427430e910d24ae08640e381fa832b11fc6c74185894e015cac695cb29a2534c305958f0321057636785dd04910566253958d29aa474c1c34155890a129c2a183f9052e041c075837f243e062c14d87ae823b1de43678070820f17449c140e182c20a5a00ac0151d2d02a61d493d8802b1ad400a800f01520384a2a811d020e00ac23f8151015a114c55484e101f6586c9a8910d0bd6247c84384fb24ae0b2c1679587032214c4a3885b92b6e52da0a8c4932a9904766b68107894e0e1c0ae823b0811038605480e128aa02b40838f4708a200ac7de84910b86576c89581512bda3c02083c0ad03090386a2a80ad0cce11fc130958d24c2114c55484e1002e586c9a885f7213a17ac8869257210e038496982cb059e041c0c885310a9257b42dc85dd2bee2ecc1f886d1043e329c11495cd1bc503ee229827e815302a4a2a8edb0902129c02b958d015a05740ac80fa81533edc09f80ad1e8100560078015023a06f400886a71f5e150c2e8834b024e02a208ec015001e04720a5c451027b48ec9b3411d823a59046f9411dac8204747db817508a24b7491d8f40823b59046b44109a932355200ac00f002a06f40088df103de00ec06dc14b28a2004477c8bcd105222c49f8404984623e5200ac00f0092047423f813d09c249842298aa9002a004c51e8143021238ac2fb802b0e6655c470480db1bfa554c713410995524984009845309c211fc02281092ae2581a0a1c1431d4105461188f9a82872aa42fb864b255208c40a18e9d0076052eb4d8e808287498400984531552138423f81091d2904f608e8d431b46047e08f803b2d36362208fcd6f28a25c044588829179a35d208ecdf3023e35a4022813d016e114c08e822907be199c3688451007600ac9e392e92b664f6a08ec3df005645ecaa38825103a44ec4149619049a0474811902524b254bc3dd85f70f9208dc2108be12db65c6208ec6670b822f3408e8f30827b047c6b48045016e0f842f1845127b5047e2298d690056047c09e8e3f1cba1d4c213413d9ad2011405b86670da2114401d802b25d245bc952824d03fe08a41188d41169e319a08fcd69023e38fc72e8231052657aa08fcd69008a114408f412f84623e5a08fc02b096e4bac95288b3116248ec0738231103e20a47ac8ebb127650fc1f585e3024e5562042c4e124c2114c55485df147a0212084c1510bbe53d48cf965081b715240a59471023e4afc1ce819501c24fdc2f58438818f114c240841b242a1a5a042c6030c0a138424092e124d901260248085018e02dc76d815101b616e4bab84e124c2114c554919f002659443c140db808a12e445888291cf63b845e68df6818f08dc02284810cb60dac063802b01b604243c2812f0b721384a39857c825f1204a5b812709c251cc2c241098c8620f4a5b40db8902196c1b58639008a036c2ba93a681b700ac02294b7097222c443f83311cee140c76c92391be5031e6d085ab09c249842298017147a10149364085846e04bc0158085018e04248a48699279a0e8406d81948213396c81081091eed031ea28823702864f2c12680451cb64fb44914085862208dc02284810b52196c1b58225002e078c8ea80c70c8652dc0938084825f04bc6eb8699002a4982097c5a91b4101260228049025e055409e8bbd274d04f6240823b0cb604f40d841559ada120411d865b1b4204f6270926102aa005c09e412f8092065c0dc8ebd008a57c409741b9890208ec32d81b90b7206c427092611552005c302860320c6465c2be412f825e24ea0d8c0452be206c449d41b980560114a5b84b9116220a40d8862f00764da41269201002e4982097c12f1cd906c67cb812f1df5065e0d88d6d0b72120411d865b1ad213840cb9260836306c46c18d551bba2f3441488b1232506c6240823b0cb6368427092610bbe065e00b9197056a15f209ed1d9232e5d6a024c049016d0396116902081a714fc7a485c11e850126a288e9a801f003c66d800f009201ca02fc4a7030e153c48f85b7049a4ee2027c14d035d0126024800f1d4d0126007804f00be00142298049055e02fa024c05f08a609d49d693512c36515409e80a5227e05dc0b084f509f613ac0029429009203940e181b700d2002c2e38b2e80d305ac35687272839012675280691166236c0248db11fb207c401580d327d504f6732805e822f36d40a68db080d34f7c752881f11a224ec6d88d771b6616ec08b405f80d2017c071c4a700ae114c05f80350191017ea2a80690aae11dc071813d0da6002c3db85e508a6586c9a890412712319ca3d829f00be2ee209ec4a701c6043601a922b0482196c1f391d523ad038e03480be81ab08fc03d4069814a01a406a94550cce1b4c25380570aae002c3db85c70ea2038c086942508a6586c9a8931503f213ec37286e901ca1e1c64b86a1194d0436253805723ca) (q (ReplayFast.packedGroup 6 0x13f437793790e4a455c64f871a825756340c395bf056103666d280b7805a1134af7813f1ade0c1cb308413211e22d4aa18d70816757bc35340ad80f202160568e8080f337a404280b7001a113401d807901663a02042c015016e02cc04280d9000a00440978df081f712a42518e54810b003400a80b701b2001405985430ba204bc7408247005a11340eb80fb02924ff40ad8017099e516c9cf82950532228404240fb802239d476b85cd2d1903660068015016e03642a1848708060044059812f1da90366a93869b002202cc0978ed2816f0054006844d016e03647f88005008a04ac07d814302963864a2785c3116644b440f822926364e7409a87851c85052e2268ff102860014022802d291a521c2fb88b311722cac40f88d904524c6c88c939d0f0a052c9a08e1b1c1a1e541a4414b8b860aaa0a1c005008a113470a8e63290e22cc595881f04524c6c9ce81350f0a3aea07dc44d0076050cb5080fa8287052c7a1412b889a3fc40028045090a00b40958b2b096e4c7c11488b3099e207c9ce931b0f0a177c967862e825711347f88005008a066407dd2fd01f503666a180b7001a036401d844d0371036605b8015001a0364242803b028a00b422685df096e4c7c45884cf10524b3c6d191f91ae90386242811c81b3003406c814f001a02dc0a140d9aa4e369205bc015001a113406c8ff10022001405b80e1089a12142a19487116617448d54109890a001400885430baa46ac459948701c3526472a40b7816e113424a8ff1090a150c2ea91ab23e90366095801501c2042406c40e1802a00340088d9f092a4bf40708938829f369409dc0051b4d04ae00695ef0276351a037d023000a408200ac015014e01bc002814f1bee053c006802d0256241c6fa40cd9bea1244066412b802a01bc095814f01660034226802d081600140818413211e22d48a296af060e386a0a7c06f000a3a7c09dd67f001904ae037800d1be60014b3f8eda80df01bc6f440cda6b237da03cd6a11d3901be750800d002a01bcb3f803b092a01e4016844d07f6521c97e88b1263e010c0ab893926d213441038201019a09341298e9f216e5ad4959880528b501be712806f002a0034059803b089a3d04b508fb280df003400a80b300de04ac7da8e2500223ea42448f4125fa499432d94651df504aea94806f892a124c72e4015801a0054037800525bd01be006801502760014016844d00de053c05695c7025605646ee412b805a11340954159acc252a20a7c005005a375c4838dd480df00146b6814f015a01bc740414f815a00442568005005a11346eb8d911b9654cca94907f0bfa184c23088a5298644ec40585b90b9a19c43208ddb0e961c748a9413b802a0014006813b1ada050e0a2952882770054006813b000a35b4002802d089a0c1cb308413211e22d48a2948f1ab104ee00a8005001a00b46a8948f1bad005600a8ea081f7125402195a102ad00562498015001a00b422683fb1abe01dca43948d0bf217fc4598b2b263e207c98d8e9b027613442ac82c508cd021601d881710564a2cac1936880df41fc89796ae802b003400a95ef1b4e04fc0568d88802b0034af796fd2a51003600a800d19b5003e2518e11029e04ba006c00d002a3a9a006c015010a003400a80fb000a003c042806f00220acc7e640fb810a005400680fa827b00d4b24865b048204341c391d51e520ad207dc08500de005400780111f9a129c02b8035090603ec7ea8453033e410408fc16f019103ee0088fcd01bf199c15940db809e002a042c01500de04f4042807300cf11fc02b866104e2172c72b80bf00ce05ac12c4085827a01bc00a8073094e11fc55480fb08a603b448f961b01c6070c0db85eb010a495c06f406f802a01bc006813c80df005409e80db1c3a01cc0028d99032a1144015803b092a4a9425b93c725d208a463288b100de093441493cd0341036e00a8e1d02b204f400a8011023e3e2406d8f8f010a052c79c411f802a366206dc03b0022047c06d8fce823f050c08f8db082b3005409e80112c823e2209ec015001e3aaa097c17f025d046605681592932061200ac01519b10406b208d3e802b1ad400a81011d2e5a3c0028483094a04640614101802a029c35a8015001e04047628def1d9602cc01d813d02fe3a1cb4d8ec682ff0524ada8487094613dc2e89465263249e40e4413d81661254097863f01de24e2097c487094613dc2a18297020e0dfc88f83a50e06063416995f4820300d49308e9a802b00540d88011025e003c0808f9d000a02b40cb817f1eca401422895db289e3c7c459881f027a24ea0bfc197015a3cf40bf8451015a3cf40dd819128fa573a0bfc45102fe06ee2e18fa082ff453c0bf419784ce247c0568057030e52f47cf86b7220210dc49d4191a6ee45ea0bfc4b51166207c438893a825f003c00a81b1020202b409781bd08fe16cc0dd8e81002256ec49d881f11664ed40f7412f815a00140bf812f037e3b6a097c1bf08a65154056812f09223b62097cf4126a213ec27a8275275a04bc2dc86430b861b341ea82352c0e08c475d412f88a200ac097417f84ce247c0bf847f038105fe133891f08a64d4427d9455032209cc7a0817f103e22cc228872c82ff5d4c8bd412f825e44aa09ec135085104bea3e812e820306c400a800f032e388408084510279) (ReplayFast.packedGroup 6 0x5400682770172129c05f8005006e52fc02a86d70406414a01bc015001a09dc05c84a7070e152402b80052c564a9421e8036804300140108aa1041600ac475807e8043114401596290041029ea4c802b002a00340028277017202fc02b94bd1d964b74aa588b30456207c03f80a72ace23aa053c35f1fc500b635f96f68043401c952401599b200b400a93c9004200b400a80a704ee23b406640a78152008400a827711da004407d80a71be2113401684f728b217f4102803911dd029e01080a7002902a606080b704ee008447680a91985032647d91b50072184c835926703b9030605b81a5004202a467340ad82fa0a3469a40a9802a0084b0b9527014f09dc2b54099876a048a042d37102c6048201fc241007d01be30591d880b733f42cc959880ab08fc2d581e1210d010601792dd2e92552a01bc037019100fe32d801d00b60894918944c8043008466c403d805e0302010c6b5004200f400a8277005a113400280410bee533ca4f4021804204ec01f801500aa00f201fc03f002a585c0108d46807f005401e803f00ab09dc24983090bee010632d82410d8d00fe00a8493061217dc01e8277007e08a404c403f80ae129c226801525ba00b4249931f099e00f401083c92316368c0a68da90bc21de42c082050082479201ec34d002a585c6f48005007e3b7401f803d002a015413b8005009a17dc54a80791dc5015602a803f802a124c18485f7007a09dc026803e807b00f41a64055804204ea01ece9b007a113496e803f014a124c45988d1061217dc2538e95091208a474085c90272196c1f386970a6657ea01fc0211abd00f61a680152c2e37a400294cf002a00f401f8277061217dc026918b002900f601e80051f6e00f400a844d000a081402a85c922e20ed47cd4055800a00f47a3803f807a0084052813a807b00f400a8493061217dc0108277007e013405f403f814a357a01ec03d089a005496e88b922aa008413b803f111e010e253891f017e09041f391d32d9100fe0528d62807b113400a92dd1172455424983090bee00fc01e84a7000a196c8c5848904820f9c34b8043111e247c08d96c880871cf402b84a7056a15542648054808309348a8403d889a005401092dd117245540cc803f094e09dc052803d111e03b201ec44d25ba22d440c88b922aa22cc2498309005a4c7c1fd8da31b4235d4268813308d613cc2f482050916406c41f8287007a0b8c078403f889a005496e88b9120645542498057094e13dc21d861300be09dc042888f2d31008600a8011005a00140108041007e01bc9e48e54807f00440028043007e37c2021c011005a1134aa5917b1caa4044ac882168083008400a8011005a11340028041008608ac0538fef0b560f242fb889d293d029e114827709260c242fb80998cb61b1a021c021000a010c44e8b2a80870f24020c021002a00440028ed500fa0044016844d25ba552c459822b103e24ec0938eb70be6520c0bb95611e7d008600a800500420104037804300de00b422680050cce45ec40f88b32ad20264098944f1cc6174caa18e68813311340169569000a04240228b2a80df09dc016844d25ba585caa588b304524e743c286f28083008400a8005094e01bc020822b02aa3ef424880a701323a02053c22b005a113400285df263e133caa88f9a8133169caed85f70b560e1c2a48f168083008403e801504ee02fc0028155089a4d842678057094e09dc2058b2b01320104056409990aa126a037c021002a09dc016844d25ba552c459822904564e743c2877914760534a4c8eba804301f400a8277004202e2021cdf9007f113424a9367008622c413c956c80430d3403e801504ee02fc010803f1d360664226801525ba22cc40f893b116a206445c880b09260c24016931f0e0222c403b801107f61344b1b855908ce193c32882050916406c01e806f029a02644788645118e13c4075406f954239e2010c07d002a09dc05f803f00fa005413b81830bb2008201fc07d002a09dc05f8015000a066405380a9007e07f415d403f889a199c75d806f27f608ac1028f571042403c1d883ab103200fc01e82c72a8a406a054c057094e00b422692dd2a9622cc45c88b50456207c8aa88191d7624ec0a681271d82178c083817723fe0934102901b01520a12083c44d25ba22cc40f8e71127503ae1fd92530b7614d434e92f2814f015c253807d002a09dc00296990306093443b84f7014e0f5c21d854d0c164764114908481b34e749ae40d5892a124466840b7802a3362059c6d300150166476805900224d647e840a78956015c27b81a9123d02160028057095613dc21d860b091203ac120865b23b201e612081e10956001402b84f70876421c02640418dae010200ac0151d2501ae24984911fb5008625580052d324684a99846d01a9005603c80a700f20054006802d089a008400283c9010a0044035889d01c209ac8af88b3103e22842088413099e17dc353931b024e04d4ad78f94815b124c248902a80d7001408c4021801a005403c8021010a11340358d6d1dc2576ca2788b3103e4c6c09a8ebd2bda39ea035c06b2bde35aa010c011001a00840598ed2804300340568079002a0664255844d04c256340c58187031202dc06c95bf121a139c26785f702563964a99861d0c42174408384f705461ea43568d7f0042)))) (q (q (ReplayFast.packedGroup 6 0x41ac661403b894e01f4b4c8ce501da14f466a4039802a003400b822f050218c4a624007802a003400b8023265a001c03b802b2bfa33a2011c023006f00ac28440358b8202ca011c039005600dc657803524c2008c2528483006a00ac00b8015001a09dc333803b0b7202b469d8453033e41049c482750e2a00fc15f91bd0422030c30e81410cbe394c283850522ca076c18080dc807700ac06a8015001a09dc01f8d070056015468040238056005c00a800d04ee00ec22990410bee012c01f805f1a72008c68f405f8056005400680170b7634fc1618eba809700ac6698cd100de333a01dc02b01aa00540068277002e199c25c88b91162240c414803b007e012c69a8d3904aa043a025c02b002e005400680551d7603d4690403f8d0e02f201dc02b19a63344667845300dd00e6b208037005600ec6568495002a003400b8cbf009612e445988b111a2449c414803f08a623ec0ba801d007232cc9b48abd22f209346588cb90622461a01fc03b005632fc01f804b805600ec2e48175196500fe01b803b005633046568015001a00b44588829024a41aa01dc18f0906128c2c68483031e0e6400b8667018500de0258cb5005700540068017006e08bc015892d1042207c40c88b3040a11447ab93c5210a122cb80806505c6075201bc03b006e00540068011007e019c02f93c51c45019e01f803b002a0034008801704ee0814228805f045e581c842900f091a124412680390142096c05f405f807e004401d8d66807f00ec00a800d04ee02e42288015001a081401d801704ee199ca2a845326a2586c27d803f04ea4eb49a884f509f6586c13b821100f205ac35780bf0bc6459448f8b91174e0604a57827b00d2092c5c4403f8da6002c5d887b72d72411c3d982f505fa1c4201dc6b5009a00d4930805f08a2005400682050076005c333803f04ee0844252845320824e2413a8079243a427c8de816b17322ed42f580c30f6e1bfc7298433028245942838af1174e0b74558405f8d0e00fe00a800d04ee017c05e403b8d6a005c3338015001a09dc369805f0076019c00b8015001a09dc3338211040a0fdc5df803f0205019e01d80151f4900eeb47803a80bf012c026c0151d2d012e06f80168077012c02f80170cce005400682770da6084410283f71f4a2efc081803b009a0bb421e80c88097017c01a848308a6107420f84e502f2005c3338015001a09dc369800b0f6e120c01a841f083a0844102909d00da02f43d687870b82012c5dc405f802e199c00a800d04ee0acc3698211040a0fdc4d989b1014a2efcb5d8f9f0b922ee41d686131f4a192c24986c92e02159445c8067120613dc02f8ef680f309dc8b9404d802a0134006406fa712133c82085f7002e16ec068406d80da3b8c00a800d002e389c7d982c3041901b600a800d04ee02f2033c0151f41015600b8015001a12e445988d1224e0232021c493029a45da00bc0170d6900fe07791b0802f005c66c402d89724eac010c49519a5006e229935109ea120402b84a7023e107a00bce9f004200b400a800d04ee0904002803f0912196c0219499002e054ca05922d0dae02f403d801b27f25b4a00bc015001a09dcb4f82410cb61b1ca598005002e052404e85490932015200bc015001a09dc8ec80bd002e01b2021c015001a09dc120865b000a010c2da803506b202f409381cd039e18540d3806708a23a7474d803b01260bb47804067802a003413b80bd042208142288005008a475415f8df51be602bc2dd84f30ac60a846f64043802a00340028451008501568038e211f423e947d385c1025901367108f9f1f423e942dd82e080873884b0a8fa4805b008400a84a7005a04f474b402d804202942538005002a003413b802d021a038a016c015001a09dc016804d08a2010a026c4a707ce23dc2eb804c808700540029007001a081405282770086093425b88b922aa0a1479e83b51d6900b625384890482196c0028015001a09dca9980cf28ca01e40374021804235b40108015001a00b49e28df6805b00b40108015001a09dc253805700aa09c472b969901da058403f8015001a09dc033407f88a2081403f914106ba3bfa03fd6f70922057a02ac4a7005a008400a800d04ee1b4c053847f00aa00243db82f900fd029e00a800d004209dc369802b00aa054400487b701fe12e4a5b88b3024e207c8bd822918c250dc03fc277040a08447dd93311f810156a2a802d804200547644021802a003413b8021005a02e432d84a7241a11242538015001a001413b8055002a003413b84a70422081400281ab2b8a114403f822903c212dc22988b52c364d445d893d51032189484384fb0dae02fca2680650dca031c8b28e5f01ce0afc3f2830080ff0054006827700ae196c253920d0422001424084532c364d445d88b8927aa132427d86d7017e1a04062841b01da139499b850704d2397c15f9165060100b600a800d04ee02e432d84a7241a11242538005002a003413b802d00ab035c05f823f03c2196c253920d000a2a843768625238900b60028055005a124c2488fbc80ab196c253920d0902001400a800d04ee5a640679465251a152c126826d063e421411496b7044a1a5c36b81e323e500b62288015005a0032010c021006f00546b24021814e005400290070056003413b80b9017e00dc0108eca806f) (q (ReplayFast.packedGroup 6 0x3df46ca8f511f0608b405186d3275600240898e168047000401980230043006c0008455090246bc3028603002e014401996ab002a02ec01386ef0026008423980450052133c0fb85c9097222cc468950b2456049c2b3856d005a1d2c36b819d1dfa051c18e8ebb06761f843a4402d8ada2cbc3a58089294100a60008455090246bcb5580510a2e1404b52916c8047172400b80150026001c00080231bc2028c3698e6700162af43db8f370bca23dc1a840238026005400b80070002008c05186d301b63772011c013002e001c0a885c9002a12e445988d10002115401180bb049a4e2436984cf0016542c3db824f0bca0d4447b8f328047004c00b80070b920054369800b0f6e17945fe8df704a23aba010c455271241040289169086a51eca3a40158002005c00380150042008c7bb40218002008c0108015000202ac0098045002e001c81080e51cb605a425c83892651008601480158026000400b8007002a008401680231f0500b600080ab004604dc02884551cce40a4a6e84cf289211a4295843480430004010802388aa12048d786050c065aac02881f7006608ec01380230dde55dc283916d05220aa4082873f00e10086010802b802e001c7474021802a0004055801300425aac267802b026e06b2015c0012d56133ca6e8e9c804300040558013002e001c7148001015601149f488b1003e3eea00ac001016235bc00980010162005cae380ab008a001c22a8051004236546c981f72d56120426791af097222cc46881670e9601c411d82a900460052010c013000202c40558d432c1222c400f8d6a802f000405a8018800f005c0098045000e199c0108477097222cc468912701761b4c005802b0f6e3f5c7e98e331e9a17943ca8169170215c464c402b8cce1b4c005800108aa4e24267802b0b7a3f6a015c6670002115482086d30bee575c005402180423a6a014c00101623682010c017002600840148f4700063ef2014c00101620114333845500ba571c6ef80611b2e05a404a8dbd0cc612e445888291596093401495b880430004009866708aa00b401a8663034600841148029005500d60018e9c805b004c333800108aa198c014802b045208e4ae380208057115402892290442097c07e829122d900a622a81e327aa11a4b1c40238c1648a484340218002014422a95cd0bee46bc9d9802108d2133c8b68435053a0aa45f1402180a211548db400da802207c45985c90972117c230800c802f001c33380010156028c009806b0da611dc25c800b022e005c7ed8fd700063d4a00bc001015611dc25c8667001605347c6400784ee001c05d8277000e005c00980450cce000422a90410da617dc00587b70a8e179425c88b3224e55d43a5809e802f001c13b80bb0026001c02282770cce000422a9041271217dc26786d300161edc2a385e5002e39748118f7902d20d440798b80802f472c3a89469045222cc2da88d12cf100568b685072aed001e00982770cce000402884a701461b4c005800709261244ae294e91efe08bc08840078026199c13b86d3001600040518015045e001c021836f1db10056009866704ee1b4c0058001014600546ec8d91009e375200ac00108aa586c30980a32b8e12e445c88b1120621fc6d3864b0d4a093416d8da2802749fc000400d800200cca008137268d001e6d38fb728d63d1a000c04d005600446708001092200ac01f817519c9000601b8007002a0034011801700fa09dc3338453094a000493084e11552004c0148863265a187488685b924ae14c40fd81c7017d00060158ce300560004010817502d900862dc8007094a114c015805b015a1e8c9c984f7236a11ec00986df0c3a11b4af14001804200d400b8015001a00ac011932d045e12e4459881f010600b445888290002001c3308cc7266a02441268161010e1492016c015001a005c011822f1166207c015802c806b008c0158ce3002a003400b822f005651ac66b4021807e00540068017004608bc25c88b3103e001c0158021005b33548c48ce28043015c07c4007805600d400384930041001e01a8015001a008c0088017045e00ac0038193199a25cc47982510c7a4652003c015001a008c00b822f005a001c0ba803b24c22aa4014953e800f00b42298035000e008c0158017002a003401c8aa90bee23cc6634039802a003400b822f005602b40648cc528d6333a016c007005600540068277002e199c01c8cfb02ea00b201cc007002a003400b8023045e00aca3585c3020234e201ac039092600d201cc0110056338400385b9002e199c229961b0072049c0258aa903f617ac92b404ba8aa00ee00a800d002e001c01582770cce34ec3db80b28073114cb0d861328aa129c02b803f002e00d432580070b7200540068023045e00ac13b866701065b3c01c88250bee093489d890315522d7433a86a31a761d2c3c986d30ffd00e600a800d002e08bc0458083087a2094b0d89032aa900d60158015001a0044698800704ee005c3339455005b00d469f4007805600b400384930922539ca2a8d3e800f00b400a800d0046004400b822f005609dc25c8007116622e42328533103e449c8aa89030ce619d4041855b024e33a401c824d007e469401d8d2a807f0054006802300fa462a016c015001a008c00b822f005600b445988b1103e20a4040800119d2) (ReplayFast.packedGroup 6 0x3e0058005002e004424a80031f3a52947d4400b800a001c00b84950012000400e8031001609440bd86b500a249fc22b8fb30b922af49f48efd117222ec0a391550bb63aec1da8139050a49240da400b800a001c00b8011092a00047c58f8927d249fc458801f1f190016002800b000e005c008800900023a4c128808502f60264009927f1dfa16a475d400b800e005c008800300023e747c3927f004500160028007003a002c0048001000e001400e800f002e00440cc927f004a066c77c4025802e12540b186172501007600086a724fe0072007c005000e00440008d991f1249fc0054005800e005c008808f001200140018d9d1f3a3e1c007802382f63e82010c02f0012112ca43948d254a22cc2fb8229103e4e74363931b0ef21e1433d8135008d007600b8d9902f6368a005c44b000e005c004865b04821b1c2fb83131d39001e00d800b000e005c00884950002007401781df1f5249fc7d985c32ac252da00ec00b000202c400b84951b421a9c9f488b1003e49fc6d1400b800e002c00e800124fe00bc004848504ee005c0cc84950cce08ec08e80d30972551ca5b88b1026a21fc1198859112200bc2ab84950012112ca4685ff263e036426b937b0f0a12fc2768eba803b005c0088009090a04747d88173065a04a4009cf950b523be2005c009090a047400080b1002e12543538da900a2526422b85cd035e368c0b4800a800f00240028003000e3e92005c7950015001e003801700221254004800300023e74028927f08ae3e842e18169276a4ca40058137026a1e547cf8f9302ba3e9a003c017000202c400180131b9217340038051092a49fc22b8dc302d21e540d7800b917222c4481887f2b92002a009c003000202c40038495002637049f488b1003e045200bc0171d01006e1a6800880270384004ce9f002600248f8800c80270024006802f00025844009801b24fe033200dc009001a00bcaf98058802b000c293800080270024aaf800d80063a5a005c6a302ca1672004c00b0012357c74e800d00025844009801b0001004e17f8de88013002c010801d000200c400180090146008c00a8025004e004c710800311ee3bdc55e8f9e802b000400480a3004600c40128015004f4ed445d85db117245542e1800108ae014400183b5274a07fc03a80e7036605a46f740258002000c13b80191e790086010801c8047000c7634021800600347c3401d8006359200ad3ff0027000c7c9400d81620002005c0e90001002600184ba800f0ba4001c007000a3a7c00a800100260064004800700461154001801d00160034028892509d654640b08f4301364eda00ec10b0001000e0098023002a00048cc8f8b003a000c7c6401d8002006479c4015803a22c443f800100260064004800d0146008401195c708aa001c6d184910029007600e8001001a028c01193b51b45007600080130032002400680a30042008cae3800708aa00746c94023800249fc0044021800200348cc80a31b41007624893b7116221fc00ac27105b5003600a80098002002400980191d02008400580228013000435380a3002237c4004808f00290026014808f002a009400e8011092a0034004800b1f5100260088013000e00140048fcc804b023c00a80250d4e009c00e8abd002223dc77c40278002004401993ff1f51009600e8011092a008c19780218022004c7c4401d8002004c00dc0191d0100560038001094a45a430e845500260064002803303a2120c05d40138002001c002801301560074714401380260004013805108aa001c49280330042006a009c001004e115400384a5000a014449284eb002a004c0128557003a3d6c0b8928324fe3eea014c007000a0a92013c007000a00741524025803a001c002800123323ed200ec007004a55e400e8021000200cc35a845500362492012c029002a004c012802700023cec001927f1d3900a600a8013004a009c00680010462014c2e3802924fe018a012c025000202ac16b4025800246647cb8001004e46640098495016a3d04012881f116657449da802924fe4092014c001000e098c330845500a2249425280330d9a1b0c3d2801b89f6006a013c011000202ac7118013002201240118001092a03da011c0112ba6000200dc2090c35004e00980070002032c27d801b0046008410440238002004c00d80070066186c010c237061a5b7200dc0010162005400680010156001c00284590036375c6ca8d55092a00446e784a524fe025c6ee401b9b3600040558015001a368400d802124fe36246a380951b4500862228d9e80370004055800d002a3684353927f028a571c25988b311a236249d08da2802b02d40004013800202c4353400da3320002003c0012332001a005c22f0019002600080191d0251ac7d68072800f1ad40008033000e006c00b80091e8200247db80130012002c76c817b1c49002e00a80091d55001e0048017002a004c003902720423ddc00586d301b5002e00b8013002a002400390271faa3ddc8108e5b2dbe1b4c414800b116206ba004c015002e0004019800900fa008400d80ba804300ac00080330042002403e8017002a004c00380bb0da6002c770804f1dc9002600080330046002400d80010046002400b8015017600ccb6b80230012000400b96ab002609ba004c017002a004c003800108aa))) (q (ReplayFast.packedGroup 2 0x104363924d0936265433d804680070004001844b000e0014055801900163e2ca928f3880170004005927f000600140558019000e124c0108f388017000400280ab00e5000e0018014800f357c00080a3000b37a4001c01b000e005c24a800300020014005800f24fe5a4c0ef801102f63eca008c1df1d55) (q (ReplayFast.packedGroup 1 0x1c000800501560064006844b1d02549474d800700060034a4388b3103e4c6c0938493005e112c98f84cf291a17dc2158229007a000400280ab0012) (ReplayFast.packedGroup 0 0x36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36088 : (runProg 6 (evenMask 217) (s36088,get4 s36088 0) p36088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h72 h74 h82 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6177 u10 10) u18 18) u74 74) u82 82)
  have u89 := (R (R (R (R Z6178 u10 10) u18 18) u74 74) u82 82)
  have u59 := (R (R (R (R Z6179 u10 10) u18 18) u74 74) u82 82)
  have u123 := (R (R (R (R Z6180 u10 10) u18 18) u74 74) u82 82)
  have u40 := (R (R (R (R (R Z7207 u10 10) u18 18) u74 74) u82 82) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3315,Z7757,(R u1 Z3 1)⟩,⟨(R u52 Z999 52),Z4488,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5587,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2558,Z7058,Z2558,Z2558⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3579,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4715 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1937 101),Z5796,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2792,(R (R (R (R Z7188 u10 10) u18 18) u74 74) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u108 Z609 108),Z3823,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1446,(R Z5098 u56 56),Z1446,Z1446⟩,⟨(R u108 Z2250 108),(R (R Z6795 u18 18) u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),(R (R Z7318 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,Z4196,Z758,Z758⟩,⟨(R u27 Z1558 27),(R Z5294 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2378,Z6927,Z2378,Z2378⟩,⟨Z3202,Z7482,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7834,(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4552,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨Z2639,(R (R Z7085 u18 18) u82 82),Z2639,Z2639⟩⟩,⟨⟨(R Z352 u69 69),Z3633,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1242,Z4919,Z1242,Z1242⟩,⟨(R u37 Z1974 37),(R Z5857 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,(R (R (R (R Z7213 u10 10) u18 18) u74 74) u82 82),Z2824,Z2824⟩⟩,⟨⟨(R Z668 u69 69),Z3873,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,(R Z5144 u56 56),Z1500,Z1500⟩,⟨(R u108 Z2267 108),Z6837,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7360,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z784,Z4268,Z784,Z784⟩,⟨(R u91 Z1596 91),Z5357,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2415,(R (R Z6953 u18 18) u82 82),Z2415,Z2415⟩,⟨Z3240,(R (R Z7526 u18 18) u82 82),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),Z4592,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u52 Z1821 52),Z5699,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R u52 Z2668 52) u56 56),Z7123,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3713,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1363 27),Z4995,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 Z2080 57),Z6729,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2855,(R (R Z7247 u10 10) u74 74),Z2855,Z2855⟩⟩,⟨⟨Z699,Z4052,Z699,Z699⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨(R u37 Z2296 37),Z6877,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),(R (R Z7405 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4328,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1627,Z5405,Z1627,Z1627⟩,⟨(R u40 Z2443 40),Z6995,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3271,(R (R Z7564 u18 18) u82 82),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3539,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1177 85),(R Z4657 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1880 37),Z5762,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7164,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3757,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5061,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2154 108),(R (R Z6755 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7284 u10 10) u74 74),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,⟨Z1538,Z5245,Z1538,Z1538⟩,⟨Z2345,(R (R Z6905 u10 10) u74 74),Z2345,Z2345⟩,⟨Z3182,Z7447,Z3182,Z3182⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4412,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1647,Z5463,Z1647,Z1647⟩,⟨Z2477,Z7034,Z2477,Z2477⟩,⟨Z3299,Z7688,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z7762,(R u1 Z8 1)⟩,⟨Z1021,Z4508,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5591,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7068 u18 18) u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3594,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1229,Z4724,Z1229,Z1229⟩,⟨(R u101 Z1941 101),(R Z5819 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,(R (R Z7193 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,⟨(R Z1470 u25 25),Z5107,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2254 108),(R (R Z6801 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z7338,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4216,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5317,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2382,(R (R Z6932 u18 18) u82 82),Z2382,Z2382⟩,⟨Z3206,(R (R Z7503 u18 18) u82 82),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z7846,Z35⟩,⟨Z1095,Z4563,Z1095,Z1095⟩,⟨Z1786,Z5656,Z1786,Z1786⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7092 u18 18) u82 82),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R u72 Z384 72),Z3642,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u72 Z1246 72),Z4930,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z1998 101),(R Z5870 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2831 u56 56),(R (R Z7229 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z673,Z3879,Z673,Z673⟩,⟨Z1504,(R Z5161 u56 56),Z1504,Z1504⟩,⟨(R u108 Z2271 108),Z6847,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7367,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z793,Z4284,Z793,Z793⟩,⟨Z1606,Z5366,Z1606,Z1606⟩,⟨Z2427,(R (R Z6958 u18 18) u82 82),Z2427,Z2427⟩,⟨Z3251,(R (R Z7533 u18 18) u82 82),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R Z4608 u56 56),Z1141,Z1141⟩,⟨(R u52 Z1828 52),Z5711,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2700,Z7132,Z2700,Z2700⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3719,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1379 91),Z5005,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2102 121),Z6736,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,(R (R Z7254 u10 10) u74 74),Z2887,Z2887⟩⟩,⟨⟨Z706,Z4080,Z706,Z706⟩,⟨Z1520,(R Z5189 u56 56),Z1520,Z1520⟩,⟨(R u101 Z2311 101),Z6889,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R (R Z7410 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z815,Z4344,Z815,Z815⟩,⟨Z1631,(R Z5413 u56 56),Z1631,Z1631⟩,⟨(R u40 Z2450 40),Z7000,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3280,Z7647,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3546,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u85 Z1186 85),Z4668,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1889 101),Z5773,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,Z7172,Z2758,Z2758⟩⟩,⟨⟨Z570,Z3763,Z570,Z570⟩,⟨(R u27 Z1403 27),(R Z5069 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2168 u74 74),(R (R Z6762 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),Z7296,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,Z4152,Z733,Z733⟩,⟨Z1542,Z5253,Z1542,Z1542⟩,⟨(R Z2353 u38 38),(R (R Z6911 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3187,Z7452,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,(R Z5495 u56 56),Z1651,Z1651⟩,⟨(R u57 Z2493 57),(R (R (R (R Z7039 u10 10) u18 18) u74 74) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3303,Z7695,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z7785,(R u1 Z18 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4520,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1734 u38 38),Z5595,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7073,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3613,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u72 Z1233 72),Z4905,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5841,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2801,(R (R Z7200 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨Z640,Z3858,Z640,Z640⟩,⟨(R u85 Z1481 85),(R Z5123 u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2259 108),Z6819,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2978 121),Z7344,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,Z4232,Z773,Z773⟩,⟨(R u27 Z1572 27),Z5330,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2392,Z6940,Z2392,Z2392⟩,⟨Z3210,(R (R Z7510 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z4575 u56 56),Z1115,Z1115⟩,⟨Z1808,(R Z5668 u56 56),Z1808,Z1808⟩,⟨(R u52 Z2651 52),Z7109,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u72 Z391 72),Z3689,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1329 u18 18) u25 25),Z4942,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u40 Z2016 40),Z6715,(R u40 Z2016 40),(R u40 Z2016 40)⟩,⟨Z2840,(R (R Z7236 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z680,Z3883,Z680,Z680⟩,⟨Z1508,Z5175,Z1508,Z1508⟩,⟨(R u108 Z2275 108),Z6854,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),Z7387,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4297 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1617,(R Z5378 u56 56),Z1617,Z1617⟩,⟨Z2431,Z6977,Z2431,Z2431⟩,⟨(R Z3260 u123 123),(R (R Z7538 u18 18) u82 82),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z4624,Z1158,Z1158⟩,⟨(R u52 (R u40 Z1837 40) 52),Z5732,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,⟨(R u37 Z2714 37),Z7140,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3743,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z5029,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2122,Z6743,Z2122,Z2122⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7260 u10 10) u74 74),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z713,Z4096,Z713,Z713⟩,⟨Z1528,Z5196,Z1528,Z1528⟩,⟨(R u101 Z2320 101),Z6895,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,Z7431,Z3172,Z3172⟩⟩,⟨⟨Z819,Z4360,Z819,Z819⟩,⟨Z1636,(R Z5439 u56 56),Z1636,Z1636⟩,⟨(R u108 Z2462 108),Z7007,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3290 u56 56),Z7657,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3564,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u85 Z1190 85),Z4684,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1894 101),Z5778,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7177 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3809,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1423 91),Z5078,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6770,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2946,Z7304,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4168,Z747,Z747⟩,⟨Z1546,Z5258,Z1546,Z1546⟩,⟨Z2361,(R (R Z6916 u10 10) u74 74),Z2361,Z2361⟩,⟨Z3194,Z7459,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z970 91),Z4448,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,Z5525,Z1655,Z1655⟩,⟨(R u121 Z2525 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3307,Z7720,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7790,(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),Z4536,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨(R u52 Z2604 52),Z7080,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u72 Z331 72),Z3617,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1237 72),Z4910,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z1970 37),(R Z5849 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2805,(R (R (R (R Z7206 u10 10) u18 18) u74 74) u82 82),Z2805,Z2805⟩⟩,⟨⟨Z654,Z3863,Z654,Z654⟩,⟨(R u85 Z1488 85),(R Z5134 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u108 Z2263 108),Z6827,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2982 121),Z7353,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,Z4244,Z777,Z777⟩,⟨(R u91 Z1586 91),Z5342,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2404,(R (R Z6947 u18 18) u82 82),Z2404,Z2404⟩,⟨(R Z3233 u59 59),(R (R Z7519 u18 18) u82 82),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z88,Z88⟩,⟨(R u85 Z1124 85),Z4584,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1815,Z5688,Z1815,Z1815⟩,⟨(R u52 Z2661 52),Z7116,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3694,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4988,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z6720,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2845,(R (R Z7242 u10 10) u74 74),Z2845,Z2845⟩⟩,⟨⟨Z687,Z3890,Z687,Z687⟩,⟨Z1512,(R Z5179 u56 56),Z1512,Z1512⟩,⟨(R u37 Z2287 37),Z6872,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3132 121),(R (R Z7399 u18 18) u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z807,Z4308,Z807,Z807⟩,⟨Z1622,(R Z5399 u56 56),Z1622,Z1622⟩,⟨Z2435,Z6983,Z2435,Z2435⟩,⟨Z3265,(R (R Z7556 u18 18) u82 82),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3530,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1173,Z4644,Z1173,Z1173⟩,⟨(R u108 Z1859 108),(R Z5747 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2734 101),Z7158,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3750,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5040,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R (R (R Z6750 u10 10) u18 18) u74 74) u82 82),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7278 u10 10) u74 74),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z720 u74 74),Z4116,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1534,Z5227,Z1534,Z1534⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,⟨Z3178,Z7438,Z3178,Z3178⟩⟩,⟨⟨(R u72 Z823 72),Z4384,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1643,Z5452,Z1643,Z1643⟩,⟨(R u108 Z2468 108),Z7025,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3294,Z7679,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3572,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,Z4700,Z1202,Z1202⟩,⟨(R u101 Z1899 101),(R Z5783 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2780,(R (R Z7183 u10 10) u74 74),Z2780,Z2780⟩⟩,⟨⟨Z596,Z3814,Z596,Z596⟩,⟨(R u91 Z1427 91),Z5085,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2203 108),Z6790,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R (R Z7311 u18 18) u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z753,Z4180,Z753,Z753⟩,⟨Z1550,(R Z5273 u56 56),Z1550,Z1550⟩,⟨Z2371,Z6921,Z2371,Z2371⟩,⟨Z3198,Z7477,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z980 91),Z4468,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,(R Z5547 u56 56),Z1659,Z1659⟩,⟨(R u52 Z2544 52),(R (R Z7051 u10 10) u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3311,Z7738,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,Z7758,(R u1 Z4 1)⟩,⟨Z1006,Z4496,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5588,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,Z7059,Z2573,Z2573⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3589,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4716 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1938 101),(R Z5798 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2793,(R (R Z7190 u10 10) u74 74),Z2793,Z2793⟩⟩,⟨⟨(R u108 Z610 108),Z3824,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,Z5100,Z1447,Z1447⟩,⟨(R u108 Z2251 108),(R (R Z6796 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),(R (R Z7319 u18 18) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z759,Z4204,Z759,Z759⟩,⟨(R u27 Z1559 27),(R Z5299 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2379,Z6929,Z2379,Z2379⟩,⟨Z3203,Z7486,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7835,(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4556,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1763,(R Z5639 u56 56),Z1763,Z1763⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7086 u18 18) u82 82),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u72 Z380 72),Z3635,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1243 72),Z4925,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u101 Z1995 101),(R Z5858 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2827 u56 56),(R (R (R (R Z7214 u10 10) u18 18) u74 74) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3874,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,(R Z5153 u56 56),Z1501,Z1501⟩,⟨(R u108 Z2268 108),Z6839,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),Z7361,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z787,Z4272,Z787,Z787⟩,⟨(R u91 Z1597 91),Z5358,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2418,(R (R Z6954 u18 18) u82 82),Z2418,Z2418⟩,⟨Z3245,(R (R Z7528 u18 18) u82 82),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z4596,Z1135,Z1135⟩,⟨Z1822,(R Z5703 u56 56),Z1822,Z1822⟩,⟨(R (R u52 Z2670 52) u56 56),Z7126,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3715,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u27 Z1365 27),Z4997,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2093 121),(R (R Z6731 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,(R (R Z7248 u10 10) u74 74),Z2856,Z2856⟩⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,⟨Z1517,Z5185,Z1517,Z1517⟩,⟨(R u101 Z2304 101),(R (R Z6884 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R (R Z7406 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4332,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1628,(R Z5408 u56 56),Z1628,Z1628⟩,⟨(R u40 Z2444 40),Z6996,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3274,(R (R Z7565 u18 18) u82 82),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3540,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1178 85),(R Z4659 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1881 37),Z5767,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7165,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3758,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2155 108),(R (R Z6758 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2931 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4140,Z726,Z726⟩,⟨Z1539,Z5248,Z1539,Z1539⟩,⟨Z2348,(R (R Z6906 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3183,Z7448,Z3183,Z3183⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4416,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1648,(R Z5477 u56 56),Z1648,Z1648⟩,⟨(R u108 Z2480 108),Z7036,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3300,Z7691,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7768,(R u1 Z9 1)⟩,⟨Z1032,Z4512,Z1032,Z1032⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R (R Z2590 u82 82) u116 116),Z7070,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3595,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1230 72),Z4728,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z1957 u104 104),(R Z5824 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2797,(R (R Z7196 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,⟨(R (R Z1473 u21 21) u25 25),Z5115,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u108 Z2255 108),(R (R Z6803 u18 18) u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),Z7340,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4220,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5320,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2386,Z6935,Z2386,Z2386⟩,⟨Z3207,(R (R Z7506 u18 18) u82 82),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,Z7848,(R u1 Z36 1)⟩,⟨Z1109,Z4564,Z1109,Z1109⟩,⟨Z1787,(R Z5659 u56 56),Z1787,Z1787⟩,⟨(R Z2646 u123 123),(R (R Z7093 u18 18) u82 82),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u72 Z385 72),Z3645,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1247 72),Z4932,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z1999 101),(R Z5871 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2834,(R (R Z7232 u10 10) u74 74),Z2834,Z2834⟩⟩,⟨⟨Z674,Z3880,Z674,Z674⟩,⟨Z1505,Z5172,Z1505,Z1505⟩,⟨(R u108 Z2272 108),Z6850,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,Z7369,Z3105,Z3105⟩⟩,⟨⟨Z796,Z4288,Z796,Z796⟩,⟨Z1608,(R Z5369 u56 56),Z1608,Z1608⟩,⟨Z2428,Z6972,Z2428,Z2428⟩,⟨Z3257,(R (R Z7534 u18 18) u82 82),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u82 82),Z4612,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u52 (R u40 Z1830 40) 52),(R Z5713 u56 56),(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,⟨(R u37 Z2703 37),Z7135,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,⟨(R u91 Z1380 91),Z5015,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2106 121),Z6737,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,(R (R Z7255 u10 10) u74 74),Z2889,Z2889⟩⟩,⟨⟨Z707,Z4084,Z707,Z707⟩,⟨Z1524,Z5190,Z1524,Z1524⟩,⟨(R u101 Z2313 101),Z6890,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,Z7424,Z3158,Z3158⟩⟩,⟨⟨Z816,(R Z4353 u56 56),Z816,Z816⟩,⟨Z1632,(R Z5414 u56 56),Z1632,Z1632⟩,⟨Z2451,Z7003,Z2451,Z2451⟩,⟨Z3283,Z7650,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3550,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u85 Z1187 85),Z4672,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1890 101),Z5774,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2760,(R (R Z7173 u10 10) u74 74),Z2760,Z2760⟩⟩,⟨⟨Z582,Z3784,Z582,Z582⟩,⟨(R u27 Z1404 27),Z5073,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2170,(R (R Z6763 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7297,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,⟨Z1543,(R Z5254 u56 56),Z1543,Z1543⟩,⟨(R Z2354 u38 38),(R (R Z6912 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3188,Z7455,Z3188,Z3188⟩⟩,⟨⟨(R u27 Z954 27),Z4432,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,(R Z5503 u56 56),Z1652,Z1652⟩,⟨(R u121 Z2516 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,Z7699,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7786,(R u65 Z19 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4524,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1735 u38 38),Z5596,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z7076,Z2594,Z2594⟩⟩,⟨⟨(R Z323 u8 8),Z3614,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,Z4907,Z1234,Z1234⟩,⟨(R u40 (R u37 Z1961 37) 40),(R Z5843 u56 56),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2802,(R (R (R (R Z7203 u10 10) u18 18) u74 74) u82 82),Z2802,Z2802⟩⟩,⟨⟨Z642,Z3859,Z642,Z642⟩,⟨(R u85 Z1482 85),Z5125,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2260 108),Z6820,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2979 121),Z7347,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨(R u91 Z1580 91),Z5333,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2398,Z6941,Z2398,Z2398⟩,⟨Z3211,(R (R Z7512 u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3390,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4576 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1812,Z5671,Z1812,Z1812⟩,⟨(R u52 Z2655 52),Z7112,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u72 Z393 72),Z3690,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z4948 u56 56),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z6716,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,⟨Z2841,(R (R Z7237 u10 10) u74 74),Z2841,Z2841⟩⟩,⟨⟨Z681,Z3885,Z681,Z681⟩,⟨Z1509,Z5176,Z1509,Z1509⟩,⟨Z2276,Z6855,Z2276,Z2276⟩,⟨(R u57 Z3117 57),Z7389,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4299 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1618,Z5379,Z1618,Z1618⟩,⟨Z2432,Z6979,Z2432,Z2432⟩,⟨(R Z3262 u123 123),(R (R Z7552 u18 18) u82 82),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3473,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨(R u108 Z1846 108),(R Z5734 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2722 u21 21),Z7142,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z541 91),Z3746,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5034,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2138 u44 44),Z6746,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7262 u10 10) u74 74),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z717,Z4100,Z717,Z717⟩,⟨Z1529,(R Z5218 u56 56),Z1529,Z1529⟩,⟨(R u101 Z2322 101),Z6896,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,Z7432,Z3173,Z3173⟩⟩,⟨⟨(R u72 Z820 72),Z4364,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1640,Z5441,Z1640,Z1640⟩,⟨Z2464,Z7008,Z2464,Z2464⟩,⟨Z3291,Z7673,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3566,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1194,Z4688,Z1194,Z1194⟩,⟨(R u101 Z1895 101),(R Z5779 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7178 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3810,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1424 91),Z5082,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6784,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2947 57),(R (R Z7308 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z749,Z4172,Z749,Z749⟩,⟨Z1547,Z5259,Z1547,Z1547⟩,⟨Z2362,Z6917,Z2362,Z2362⟩,⟨Z3195,Z7460,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z971 91),(R Z4456 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z5526,Z1656,Z1656⟩,⟨(R u121 Z2529 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3308,Z7721,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7794,(R u65 Z25 65)⟩,⟨(R u85 Z1073 85),(R Z4540 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1759,Z5611,Z1759,Z1759⟩,⟨(R Z2620 u59 59),Z7081,(R Z2620 u59 59),(R Z2620 u59 59)⟩⟩,⟨⟨(R u72 Z334 72),Z3619,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1238,Z4913,Z1238,Z1238⟩,⟨(R u37 Z1971 37),Z5852,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2806,(R (R (R (R Z7209 u10 10) u18 18) u74 74) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z660,Z3864,Z660,Z660⟩,⟨Z1489,Z5135,Z1489,Z1489⟩,⟨(R u108 Z2264 108),Z6829,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2998,Z7356,Z2998,Z2998⟩⟩,⟨⟨Z778,Z4248,Z778,Z778⟩,⟨(R u91 Z1590 91),Z5345,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,(R (R Z6948 u18 18) u82 82),Z2406,Z2406⟩,⟨(R Z3234 u59 59),(R (R Z7520 u18 18) u82 82),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1125 85),Z4585,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1817,(R Z5689 u56 56),Z1817,Z1817⟩,⟨(R u52 Z2662 52),Z7118,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3696,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4992,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z6721,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨Z2850,(R (R Z7243 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z691,Z3891,Z691,Z691⟩,⟨Z1513,Z5180,Z1513,Z1513⟩,⟨(R u37 Z2290 37),Z6873,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),(R (R Z7400 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4312,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1624,Z5401,Z1624,Z1624⟩,⟨(R u40 Z2437 40),Z6986,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3267,(R (R Z7558 u18 18) u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1174 u21 21),Z4648,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5748 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7160,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3752,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),(R Z5043 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6752 u10 10) u74 74),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z7280 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z721,Z4120,Z721,Z721⟩,⟨Z1535,Z5235,Z1535,Z1535⟩,⟨Z2339,(R (R Z6901 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3179,Z7441,Z3179,Z3179⟩⟩,⟨⟨Z826,Z4388,Z826,Z826⟩,⟨Z1644,Z5457,Z1644,Z1644⟩,⟨Z2471,Z7026,Z2471,Z2471⟩,⟨Z3295,Z7680,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3574,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,Z4704,Z1203,Z1203⟩,⟨(R u101 Z1901 101),(R Z5784 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,(R (R Z7185 u10 10) u74 74),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z598 108),Z3816,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1428 91),Z5089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2205 108),Z6791,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),(R (R Z7314 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,Z4184,Z754,Z754⟩,⟨Z1552,Z5276,Z1552,Z1552⟩,⟨Z2374,Z6922,Z2374,Z2374⟩,⟨Z3199,Z7478,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z982 91),Z4472,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5550,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2552 52),(R (R Z7052 u10 10) u74 74),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3312,Z7739,Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7760,(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),(R Z4500 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5589,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2584,Z7065,Z2584,Z2584⟩⟩,⟨⟨(R Z272 u38 38),Z3591,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4719 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),Z5805,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2794,(R (R Z7191 u10 10) u74 74),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z611 108),Z3830,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1450,Z5102,Z1450,Z1450⟩,⟨(R u108 Z2252 108),(R (R Z6797 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z7333,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z760,Z4208,Z760,Z760⟩,⟨(R u27 Z1560 27),(R Z5308 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2380,Z6930,Z2380,Z2380⟩,⟨Z3204,(R (R Z7501 u18 18) u82 82),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,Z7836,(R u65 Z33 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4560,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1765,(R Z5648 u56 56),Z1765,Z1765⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7089 u18 18) u82 82),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u72 Z381 72),Z3639,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u72 Z1244 72),Z4927,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1996 101),(R Z5863 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2829 u56 56),(R (R Z7227 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3875,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,Z5156,Z1502,Z1502⟩,⟨(R u108 Z2269 108),Z6843,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),Z7364,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z789,Z4276,Z789,Z789⟩,⟨(R u91 Z1598 91),Z5361,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2420,(R (R Z6956 u18 18) u82 82),Z2420,Z2420⟩,⟨Z3246,(R (R Z7529 u18 18) u82 82),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z4600,Z1136,Z1136⟩,⟨(R u52 (R u40 Z1824 40) 52),(R Z5704 u56 56),(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7128,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1372 27),Z4999,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2096 121),Z6733,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R (R Z7251 u10 10) u74 74),Z2857,Z2857⟩⟩,⟨⟨Z701,Z4060,Z701,Z701⟩,⟨Z1518,(R Z5187 u56 56),Z1518,Z1518⟩,⟨(R u101 Z2307 101),Z6885,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R (R Z7408 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z813,Z4336,Z813,Z813⟩,⟨Z1629,Z5409,Z1629,Z1629⟩,⟨Z2445,Z6998,Z2445,Z2445⟩,⟨Z3276,Z7643,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3542,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,(R Z4660 u56 56),Z1180,Z1180⟩,⟨(R u37 Z1885 37),Z5768,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7166,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2157 108),(R (R Z6759 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2932 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,Z4144,Z728,Z728⟩,⟨Z1540,Z5251,Z1540,Z1540⟩,⟨(R Z2350 u38 38),(R (R Z6907 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3184,Z7450,Z3184,Z3184⟩⟩,⟨⟨Z936,Z4420,Z936,Z936⟩,⟨Z1649,(R Z5484 u56 56),Z1649,Z1649⟩,⟨(R Z2485 u104 104),(R (R Z7037 u10 10) u74 74),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3301,Z7692,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z7782,(R u1 Z11 1)⟩,⟨(R Z1036 u82 82),Z4515,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1726,Z5593,Z1726,Z1726⟩,⟨(R (R Z2591 u82 82) u116 116),Z7071,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3596,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨Z1958,(R Z5834 u56 56),Z1958,Z1958⟩,⟨Z2799,(R (R Z7197 u10 10) u74 74),Z2799,Z2799⟩⟩,⟨⟨Z621,Z3841,Z621,Z621⟩,⟨(R u85 Z1475 85),Z5120,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2256 108),(R (R Z6804 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z7341,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,Z4224,Z771,Z771⟩,⟨(R u27 Z1570 27),(R Z5323 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2388,Z6936,Z2388,Z2388⟩,⟨Z3208,(R (R Z7507 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z4568,Z1110,Z1110⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u52 Z2649 52),(R (R Z7094 u18 18) u82 82),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u72 Z387 72),Z3661,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1249,Z4935,Z1249,Z1249⟩,⟨(R u101 Z2000 101),Z6713,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,(R (R Z7233 u10 10) u74 74),Z2837,Z2837⟩⟩,⟨⟨Z675,Z3881,Z675,Z675⟩,⟨Z1506,Z5173,Z1506,Z1506⟩,⟨(R u108 Z2273 108),Z6851,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),Z7383,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4292,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1609,Z5376,Z1609,Z1609⟩,⟨Z2429,Z6973,Z2429,Z2429⟩,⟨(R Z3258 u123 123),(R (R Z7536 u18 18) u82 82),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨(R u40 Z1831 40),Z5716,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u37 Z2708 37),Z7136,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3724,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R Z5017 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2112,Z6739,Z2112,Z2112⟩,⟨Z2894,(R (R Z7256 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨Z711,Z4088,Z711,Z711⟩,⟨Z1526,Z5191,Z1526,Z1526⟩,⟨(R u101 Z2316 101),Z6891,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3161,Z7428,Z3161,Z3161⟩⟩,⟨⟨(R u72 Z817 72),(R Z4355 u56 56),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1634,Z5431,Z1634,Z1634⟩,⟨(R u40 Z2455 40),Z7004,(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨(R Z3285 u56 56),Z7654,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3551,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u85 Z1188 85),Z4676,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1891 101),(R Z5775 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2762,(R (R (R (R Z7174 u10 10) u18 18) u74 74) u82 82),Z2762,Z2762⟩⟩,⟨⟨(R Z586 u10 10),Z3794,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1421 91),Z5075,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2188,(R (R Z6765 u18 18) u82 82),Z2188,Z2188⟩,⟨(R u121 Z2942 121),Z7298,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,⟨Z1544,Z5255,Z1544,Z1544⟩,⟨(R Z2355 u38 38),(R (R Z6914 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,Z7456,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z964 91),Z4436,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,(R Z5504 u56 56),Z1653,Z1653⟩,⟨(R u121 Z2519 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3305,Z7700,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7788,(R u65 Z21 65)⟩,⟨(R Z1040 u116 116),Z4528,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u52 Z2597 52),Z7077,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3615,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u72 Z1235 72),Z4908,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R Z5847 u56 56),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2803,(R (R (R (R Z7204 u10 10) u18 18) u74 74) u82 82),Z2803,Z2803⟩⟩,⟨⟨Z643,Z3860,Z643,Z643⟩,⟨Z1483,Z5128,Z1483,Z1483⟩,⟨(R u108 Z2261 108),Z6823,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2980 121),Z7350,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z775,(R Z4239 u56 56),Z775,Z775⟩,⟨(R u91 Z1584 91),Z5340,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2401,Z6943,Z2401,Z2401⟩,⟨Z3219,(R (R Z7513 u18 18) u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u18 18),Z4580,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1813,Z5682,Z1813,Z1813⟩,⟨(R u52 Z2656 52),Z7113,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u72 Z396 72),Z3691,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R Z4962 u56 56),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z6717 u18 18) u82 82),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,⟨Z2842,(R (R Z7238 u10 10) u74 74),Z2842,Z2842⟩⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R u37 Z2278 37),Z6869,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7390,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4300 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,Z5380,Z1620,Z1620⟩,⟨Z2433,Z6980,Z2433,Z2433⟩,⟨(R Z3263 u123 123),(R (R Z7554 u18 18) u82 82),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3475,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),(R Z4636 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R u101 Z2729 101),Z7143,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3747,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5036,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6748 u10 10) u74 74),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R Z2909 u104 104),(R (R Z7263 u10 10) u74 74),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4108 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1530,Z5222,Z1530,Z1530⟩,⟨Z2325,Z6898,Z2325,Z2325⟩,⟨Z3174,Z7434,Z3174,Z3174⟩⟩,⟨⟨(R u72 Z821 72),Z4368,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1641,Z5443,Z1641,Z1641⟩,⟨Z2465,Z7022,Z2465,Z2465⟩,⟨Z3292,Z7675,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z191,Z3569,Z191,Z191⟩,⟨Z1199,Z4692,Z1199,Z1199⟩,⟨(R u101 Z1896 101),Z5780,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7179 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3811,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1425 91),Z5083,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2198 108),Z6787,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),(R (R Z7309 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,(R Z4175 u56 56),Z751,Z751⟩,⟨Z1548,Z5262,Z1548,Z1548⟩,⟨Z2365,(R (R Z6918 u18 18) u82 82),Z2365,Z2365⟩,⟨Z3196,Z7474,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z973 91),Z4460,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z5527,Z1657,Z1657⟩,⟨Z2537,(R (R Z7048 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3309,Z7735,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7795,(R u65 Z26 65)⟩,⟨(R u85 Z1077 85),Z4544,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1760,Z5616,Z1760,Z1760⟩,⟨Z2632,(R (R Z7083 u18 18) u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z335 72),Z3620,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1239 72),Z4916,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z1972 37),(R Z5853 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2817,(R (R (R (R Z7210 u10 10) u18 18) u74 74) u82 82),Z2817,Z2817⟩⟩,⟨⟨(R Z665 u69 69),Z3866,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),Z5136,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2265 108),Z6830,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,Z7357,Z3052,Z3052⟩⟩,⟨⟨Z781,Z4252,Z781,Z781⟩,⟨(R u91 Z1591 91),Z5355,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2407,(R (R Z6949 u18 18) u82 82),Z2407,Z2407⟩,⟨(R Z3236 u59 59),(R (R Z7522 u18 18) u82 82),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1129 85),Z4587,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨(R u52 Z2663 52),Z7119,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3708,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4993,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u57 Z2067 57),Z6722,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2853,(R (R Z7245 u10 10) u74 74),Z2853,Z2853⟩⟩,⟨⟨(R Z694 u10 10),Z3906,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1514,Z5181,Z1514,Z1514⟩,⟨(R u37 Z2291 37),Z6875,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R (R Z7401 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4320,Z809,Z809⟩,⟨Z1625,Z5403,Z1625,Z1625⟩,⟨Z2438,Z6990,Z2438,Z2438⟩,⟨Z3268,(R (R Z7559 u18 18) u82 82),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z141,Z141⟩,⟨(R u85 Z1175 85),Z4652,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1878 37),(R Z5749 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),Z7161,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3754,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z5053 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2144 108),(R (R Z6753 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2917 57),(R (R Z7281 u10 10) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4124,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1536,Z5240,Z1536,Z1536⟩,⟨Z2341,(R (R Z6902 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3180,Z7442,Z3180,Z3180⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨Z1645,(R Z5460 u56 56),Z1645,Z1645⟩,⟨(R u108 Z2473 108),Z7028,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3297,Z7681,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z247,Z3575,Z247,Z247⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5785 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2784,(R (R Z7186 u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨(R u108 Z600 108),Z3817,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),Z5090,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2207,Z6792,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R (R Z7315 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z755,Z4188,Z755,Z755⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨Z2376,Z6923,Z2376,Z2376⟩,⟨Z3200,Z7480,Z3200,Z3200⟩⟩,⟨⟨Z985,Z4476,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5568 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2553 52),(R (R Z7054 u18 18) u82 82),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3313,Z7740,Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,Z7761,(R u1 Z7 1)⟩,⟨(R u52 Z1009 52),Z4504,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5590,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2588 u116 116),Z7067,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3593,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4720 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),(R Z5813 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2795,(R (R Z7192 u10 10) u74 74),Z2795,Z2795⟩⟩,⟨⟨(R Z612 u74 74),Z3835,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5103,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2253 108),(R (R Z6800 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),Z7334,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z765,Z4212,Z765,Z765⟩,⟨(R u27 Z1564 27),(R Z5309 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2381,Z6931,Z2381,Z2381⟩,⟨Z3205,(R (R Z7502 u18 18) u82 82),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,Z7840,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4561,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1773,(R Z5649 u56 56),Z1773,Z1773⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7090 u18 18) u82 82),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u72 Z382 72),Z3641,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1245,Z4929,Z1245,Z1245⟩,⟨(R u101 Z1997 101),(R Z5869 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2830 u56 56),(R (R Z7228 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z671,Z3876,Z671,Z671⟩,⟨Z1503,Z5159,Z1503,Z1503⟩,⟨(R u108 Z2270 108),Z6846,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3097 108),Z7365,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z790,Z4280,Z790,Z790⟩,⟨Z1603,Z5363,Z1603,Z1603⟩,⟨Z2424,(R (R Z6957 u18 18) u82 82),Z2424,Z2424⟩,⟨Z3247,(R (R Z7530 u18 18) u82 82),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R u40 Z1825 40),Z5705,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7131,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5000,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u121 Z2100 121),(R (R Z6734 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R (R Z7252 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨Z705,Z4076,Z705,Z705⟩,⟨Z1519,(R Z5188 u56 56),Z1519,Z1519⟩,⟨(R u101 Z2310 101),(R (R Z6887 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R (R Z7409 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4340,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1630,(R Z5412 u56 56),Z1630,Z1630⟩,⟨(R u40 Z2449 40),Z6999,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3277,Z7646,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3545,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1184,Z4664,Z1184,Z1184⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5770 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2753,Z7170,Z2753,Z2753⟩⟩,⟨⟨Z565,Z3762,Z565,Z565⟩,⟨(R u27 Z1402 27),Z5068,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2160,(R (R Z6761 u10 10) u74 74),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z7293 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z729,Z4148,Z729,Z729⟩,⟨Z1541,Z5252,Z1541,Z1541⟩,⟨(R Z2351 u38 38),(R (R Z6908 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3186,Z7451,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z941 27),Z4424,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R Z5490 u56 56),Z1650,Z1650⟩,⟨(R u57 Z2490 57),(R (R Z7038 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,Z7694,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z7784,(R u1 Z16 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4516,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1733 u38 38),(R Z5594 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2592 u82 82),Z7072,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z300,Z3602,Z300,Z300⟩,⟨Z1232,Z4904,Z1232,Z1232⟩,⟨(R u40 (R u37 Z1959 37) 40),(R Z5839 u56 56),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2800,(R (R Z7199 u10 10) u74 74),Z2800,Z2800⟩⟩,⟨⟨Z628,Z3854,Z628,Z628⟩,⟨Z1477,Z5122,Z1477,Z1477⟩,⟨(R u108 Z2257 108),(R (R Z6805 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z7343,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z772,Z4228,Z772,Z772⟩,⟨(R u27 Z1571 27),Z5328,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2389,Z6937,Z2389,Z2389⟩,⟨Z3209,(R (R Z7509 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z4572,Z1111,Z1111⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨(R u52 Z2650 52),Z7108,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u72 Z390 72),Z3663,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1307,Z4940,Z1307,Z1307⟩,⟨(R Z2009 u104 104),(R (R Z6714 u10 10) u74 74),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2839,(R (R Z7235 u10 10) u74 74),Z2839,Z2839⟩⟩,⟨⟨Z679,Z3882,Z679,Z679⟩,⟨Z1507,(R Z5174 u56 56),Z1507,Z1507⟩,⟨(R u108 Z2274 108),Z6853,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3110 57),Z7386,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4296,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1616,Z5377,Z1616,Z1616⟩,⟨Z2430,Z6976,Z2430,Z2430⟩,⟨(R Z3259 u123 123),(R (R Z7537 u18 18) u82 82),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z4620,Z1155,Z1155⟩,⟨(R u52 Z1834 52),(R Z5721 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2712 37),Z7139,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3742,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5020,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2117,Z6742,Z2117,Z2117⟩,⟨Z2900,(R (R Z7259 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z712,Z4092,Z712,Z712⟩,⟨Z1527,Z5192,Z1527,Z1527⟩,⟨(R u101 Z2317 101),Z6892,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,Z7429,Z3166,Z3166⟩⟩,⟨⟨(R u72 Z818 72),(R Z4356 u56 56),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨(R Z2458 u44 44),Z7006,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3288 u56 56),Z7655,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3563,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1189 85),(R Z4680 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1892 101),Z5776,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,(R (R Z7176 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3799,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1422 91),Z5076,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6768,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7301,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z742,Z4164,Z742,Z742⟩,⟨Z1545,Z5256,Z1545,Z1545⟩,⟨Z2358,(R (R Z6915 u10 10) u74 74),Z2358,Z2358⟩,⟨Z3193,Z7458,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,(R Z5505 u56 56),Z1654,Z1654⟩,⟨(R u121 Z2523 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3306,Z7703,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7789,(R u65 Z22 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4532,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1737 u38 38),(R Z5604 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2600 52),Z7079,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z326,Z3616,Z326,Z326⟩,⟨Z1236,Z4909,Z1236,Z1236⟩,⟨(R u37 Z1969 37),(R Z5848 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,(R (R (R (R Z7205 u10 10) u18 18) u74 74) u82 82),Z2804,Z2804⟩⟩,⟨⟨Z647,Z3861,Z647,Z647⟩,⟨(R u85 Z1487 85),Z5133,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2262 108),Z6824,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2981 121),Z7351,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,(R Z4240 u56 56),Z776,Z776⟩,⟨(R u91 Z1585 91),Z5341,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2403,Z6944,Z2403,Z2403⟩,⟨(R Z3232 u59 59),(R (R Z7516 u18 18) u82 82),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3432,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u85 Z1123 85),Z4583,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1814,Z5684,Z1814,Z1814⟩,⟨(R u52 Z2657 52),Z7115,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3692,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4979,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z6719,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨Z2843,(R (R Z7239 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z686,Z3888,Z686,Z686⟩,⟨Z1511,Z5178,Z1511,Z1511⟩,⟨(R u37 Z2285 37),Z6871,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3123 57),Z7395,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4304,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1621,Z5381,Z1621,Z1621⟩,⟨Z2434,Z6982,Z2434,Z2434⟩,⟨Z3264,(R (R Z7555 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3477,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u21 21),Z4640,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1853 108),(R Z5739 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),Z7144,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3749,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,(R Z5038 u56 56),Z1394,Z1394⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6749 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7264 u10 10) u74 74),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z719 u74 74),Z4112,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1533,Z5223,Z1533,Z1533⟩,⟨Z2329,Z6899,Z2329,Z2329⟩,⟨Z3175,Z7435,Z3175,Z3175⟩⟩,⟨⟨Z822,Z4380,Z822,Z822⟩,⟨Z1642,(R Z5450 u56 56),Z1642,Z1642⟩,⟨(R u108 Z2467 108),Z7024,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3293,Z7676,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3570,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,(R Z4696 u56 56),Z1201,Z1201⟩,⟨(R u101 Z1898 101),Z5782,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7182 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3813,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1426 91),(R Z5084 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2201 108),Z6788,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),(R (R Z7310 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z752,(R Z4176 u56 56),Z752,Z752⟩,⟨Z1549,(R Z5264 u56 56),Z1549,Z1549⟩,⟨Z2369,Z6920,Z2369,Z2369⟩,⟨Z3197,Z7476,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z977 91),Z4464,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,Z5529,Z1658,Z1658⟩,⟨Z2541,(R (R Z7050 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3310,Z7736,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z7796,(R u65 Z27 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4548,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1761,(R Z5634 u56 56),Z1761,Z1761⟩,⟨Z2636,(R (R Z7084 u18 18) u82 82),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z336 72),Z3632,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u72 Z1241 72),(R Z4917 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z1973 37),Z5854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2821,(R (R (R (R Z7212 u10 10) u18 18) u74 74) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R Z666 u69 69),Z3868,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1496 u89 89),Z5141,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2266 108),Z6833,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u52 Z3070 52),Z7359,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z783,Z4264,Z783,Z783⟩,⟨(R u91 Z1592 91),Z5356,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2414,(R (R Z6950 u18 18) u82 82),Z2414,Z2414⟩,⟨Z3239,(R (R Z7525 u18 18) u82 82),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1130 85),Z4588,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u40 Z1819 40),Z5691,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u52 Z2667 52),Z7122,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3710,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4994,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u57 Z2070 57),Z6725,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2854,(R (R Z7246 u10 10) u74 74),Z2854,Z2854⟩⟩,⟨⟨(R Z697 u10 10),Z3962,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1515,(R Z5183 u56 56),Z1515,Z1515⟩,⟨(R u37 Z2294 37),Z6876,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),(R (R Z7402 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,Z4324,Z810,Z810⟩,⟨Z1626,(R Z5404 u56 56),Z1626,Z1626⟩,⟨Z2439,Z6992,Z2439,Z2439⟩,⟨Z3270,(R (R Z7560 u18 18) u82 82),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z161,Z3538,Z161,Z161⟩,⟨(R u85 Z1176 85),Z4656,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1879 37),Z5760,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),Z7162,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5060,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2145 108),(R (R Z6754 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2924 57),(R (R Z7282 u10 10) u74 74),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4128,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1537,(R Z5243 u56 56),Z1537,Z1537⟩,⟨Z2342,(R (R (R (R Z6903 u10 10) u18 18) u74 74) u82 82),Z2342,Z2342⟩,⟨Z3181,Z7444,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R Z4408 u56 56),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨Z1646,Z5462,Z1646,Z1646⟩,⟨(R u108 Z2474 108),Z7029,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3298,Z7685,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3578,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1212,(R Z4712 u56 56),Z1212,Z1212⟩,⟨(R u101 Z1936 101),Z5788,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,(R (R Z7187 u10 10) u74 74),Z2790,Z2790⟩⟩,⟨⟨Z608,Z3818,Z608,Z608⟩,⟨(R u91 Z1430 91),Z5091,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2222 u123 123),(R (R Z6794 u18 18) u82 82),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2953 57),(R (R Z7317 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z757,Z4192,Z757,Z757⟩,⟨(R u27 Z1554 27),Z5292,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2377,Z6926,Z2377,Z2377⟩,⟨Z3201,Z7481,Z3201,Z3201⟩⟩,⟨⟨Z989,Z4484,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5583 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2555 52),Z7056,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3314,Z7754,Z3314,Z3314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36088 ok36088)
