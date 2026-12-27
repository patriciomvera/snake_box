import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s23039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 116559910174766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679501) (lf 9150548947436481200212) (lf 1679501) (lf 1679501)) (node (lf 1007733) (lf 1153011673956614180) (lf 1007733) (lf 1007733))) (node (node (lf 927837190347636870) (lf 16913031292) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446957) (lf 9150539907251877609496) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376104027) (lf 999897533097164814) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8707854076080038838292) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983952621706) (lf 1026927928967725100) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416622761) (lf 6420223629252828135454) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 666610819303374862) (lf 17248821471) (lf 17248821471)) (node (lf 70926889525313) (lf 8781641067768174051376) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1008911880453079192) (lf 1144037459983581280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575599) (lf 9371900847131911159852) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 14765064284) (lf 62129722662957) (lf 62129722662957)) (lf 3408169))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 131954281152576) (lf 59926672416805) (lf 59926672416805)) (node (lf 16107815116) (lf 9298240003512342544486) (lf 16107815116) (lf 16107815116)) (node (lf 1728691) (lf 1153018271026380848) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371454885892) (lf 1080971123154092056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 434227) (lf 1134999473395925020) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 1112511164757819428) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768221) (lf 1044956070164529178) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 963877534721294388) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 8412670147600688250910) (lf 138001394393243) (lf 138001394393243)) (node (lf 13134604257418382426148) (lf 1062930885047582740) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304224751857) (lf 9445732885811436437596) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 99517413499043) (lf 1144052853146370172) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241696) (lf 7084387489496965791790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9298240007368016167084) (lf 140753058726016) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 10201686040) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025420) (lf 138553498501216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134705007206549) (lf 135804451094620) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 1062971567246245982) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 136352529055772) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 837768490630152220) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690001951) (lf 1071960077420576828) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 9445795903220870905888) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592731) (lf 1008911878976176192) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311925) (lf 9150368779262130241576) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 792721504474628128) (lf 131407277777063) (lf 131407277777063)) (lf 3293443)) (node (node (lf 6912548903) (lf 16107044892) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 9372080992216517935150) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773485231) (lf 1071938084570775572) (lf 140203773485231) (lf 140203773485231)) (lf 3277117))) (node (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 131404458745999) (lf 810731499300290584) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967255) (lf 96766419460144) (lf 8120967255) (lf 8120967255)) (node (lf 136905641238713) (lf 8707854072781503954958) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 774711504212951080) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 1008923970718318620) (lf 1564823) (lf 1564823)) (node (lf 9371954918370892693662) (lf 140753059078272) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9408965512754617893054) (lf 127555965780010) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342732825) (lf 1117009265149542484) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697964) (lf 9371900844932887904296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9150666052579048063144) (lf 1114154) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195163)) (node (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679555) (lf 9372062984415078187066) (lf 1679555) (lf 1679555)) (node (lf 132507192107185) (lf 792721504743063584) (lf 132507192107185) (lf 132507192107185)) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 136351119769646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 8855473099850629562452) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 120955675050026) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 711652313336627224) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 9150593950447406153752) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853203) (lf 1112485874916261908) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 6493974574551758274586) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477275) (lf 1144021519279570988) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 8855193846986918133790) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 9530572814) (lf 15101304993) (lf 15101304993)) (node (lf 70926620958785) (lf 15570796604) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 1144039662764933220) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 9371954890327439704108) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 15973023854) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 117661971955796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 9372063014101892137072) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 1071960074803331132) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 86870746972188) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466531) (lf 954857684640038940) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 135804584968234) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067049149) (lf 792721498568998944) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 1116999922052169780) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 8855401012569777553438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 130307766132901) (lf 84671522488346) (lf 130307766132901) (lf 130307766132901)) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 94568200896536) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421873) (lf 8486367060699206123566) (lf 106115691421873) (lf 106115691421873)) (node (lf 9298240007367613317292) (lf 792711609138413582) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 10604339230) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 138553766936676) (lf 61026184060971) (lf 61026184060971)) (node (lf 134154714497172) (lf 130853897306222) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547829) (lf 140753058758784) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 810734803673841694) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 954865381221548060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862875) (lf 15973376110) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872510601273245884) (lf 8191147092427720228900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191075032088930599054) (lf 1080971125838446656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95507501207548606221221916) (lf 9297969753449839362088) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1108016365720846502) (lf 1062937482117349408) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 11342766215) (lf 92369580261406) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 9371810782835944980538) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8855513644349823500462) (lf 84671790923802) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408193))) (node (node (node (lf 112159649513604) (lf 14362435670) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071961176731410574) (lf 1008889885857382424) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 2023564) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 8117288049742616723476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302635278484) (lf 954870334661230632) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 1135030259721961500) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 84671791693850) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 1071978764487606314) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625612834976808796184) (lf 1144030866671910996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1135012671898681516) (lf 9372080988917983051816) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1117024664621449384) (lf 129751499767850) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3326235)) (node (node (lf 128104984289447) (lf 102266124582956) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695939) (lf 9150539929242110165056) (lf 1695939) (lf 1695939)) (node (lf 17248952559) (lf 127554087387168) (lf 17248952559) (lf 17248952559)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9298239993616737894484) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 140746884644906) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 878297595049787416) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1144001175226662940) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846151899) (lf 1112485875318915098) (lf 16846151899) (lf 16846151899)) (node (lf 70926889361469) (lf 8191093043734633545754) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569883) (lf 1008901983371526190) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 7822194193255813709854) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 738671711876317204) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 1044956072446230588) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078370853) (lf 1117024662070427760) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9298239971626505338924) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 1062970467466182748) (lf 139104396091627) (lf 139104396091627)) (lf 3326251))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 131955623329876) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 135800021909530) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 15838838892) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 107214463729692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 1116987273641295900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9298167940976811344076) (lf 135805658841130) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224653533) (lf 8781442900588476366880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357582479) (lf 1116994971498381370) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 9298194927933650157598) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041039229092) (lf 990876589544407066) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141303956119745)) (node (node (lf 6641602578041397330052) (lf 11274616860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744817) (lf 9150539919346505515054) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826572574767) (lf 720657313635237908) (lf 69826572574767) (lf 69826572574767)) (lf 3522871))) (node (node (node (lf 756688309476966532) (lf 11543863340) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049810447) (lf 136355548954736) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 135800021942298) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 6493974567954688507918) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 1116994970222805020) (lf 1564857) (lf 1564857)) (node (lf 123710025097375) (lf 1062970470351863900) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634616894) (lf 130852890460196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9297996775047603634216) (lf 103916399665325) (lf 103916399665325)) (node (lf 136905372803303) (lf 11006967844) (lf 136905372803303) (lf 136905372803303)) (lf 3293455)) (node (node (lf 11745419399) (lf 116558836432926) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 9298113878533520130106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1974385) (lf 990876589812842522) (lf 1974385) (lf 1974385)) (lf 3178821))) (node (node (node (lf 1171471) (lf 15301959780) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 7822194189957278826520) (lf 26941189365801) (lf 26941189365801)) (node (lf 991317) (lf 129754385711212) (lf 991317) (lf 991317)) (node (lf 8389615675) (lf 1071938082556952596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1117019159478976540) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329633) (lf 103363489366076) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 120958090969136) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10625756967207516209176) (lf 1117010364661170262) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 7822284272944942678060) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 999895883427070000) (lf 16040960235) (lf 16040960235)) (lf 3490079)) (node (node (lf 128104984289445) (lf 123156845821996) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 9371981922920320254016) (lf 1794243) (lf 1794243)) (node (lf 132507057856689) (lf 90169349062692) (lf 132507057856689) (lf 132507057856689)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 138550948364346) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714383) (lf 9372081013107238862932) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 999895883695505456) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 1026913080728420380) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810525) (lf 98417296883748) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8191147086930162090010) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 1116999921649516590) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 7084333437505344225310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 9933226004) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969537) (lf 140752387571806) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274378863047984037892) (lf 1135043454868357240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 7084360467899201519662) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091597) (lf 1062971566977810526) (lf 139104396091597) (lf 139104396091597)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 123159664394326) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820693) (lf 135801498304560) (lf 6241820693) (lf 6241820693)) (node (lf 16980582645) (lf 127558113919068) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080579607) (lf 123158389325852) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 837765192095219740) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135028616763703500) (lf 127555362750512) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527037) (lf 1044956070567182368) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 1144021520219095098) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 7822194198753371848744) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008067021611172) (lf 1071941382837223450) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506746634698944)) (node (node (lf 8412526040113556504708) (lf 14227767324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 9150620984139798331438) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192090799) (lf 9933258772) (lf 132507192090799) (lf 132507192090799)) (lf 3473723))) (node (node (node (lf 92369178402950) (lf 12080734260) (lf 92369178402950) (lf 92369178402950)) (node (lf 131403519221927) (lf 139654620758136) (lf 131403519221927) (lf 131403519221927)) (node (lf 712789) (lf 12013633578) (lf 712789) (lf 712789)) (node (lf 2023655) (lf 8117360104038119899150) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 1116979578335592478) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 1008922871206674460) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 1153057309192093790) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 999895880608120874) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528793629) (lf 1008922877850550356) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 8486457129393218813992) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789388457) (lf 1071946880395362340) (lf 132506789388457) (lf 132506789388457)) (lf 3227925)) (node (node (lf 1384489) (lf 136350046027806) (lf 1384489) (lf 1384489)) (node (lf 178127595274244) (lf 9150666026733141884986) (lf 178127595274244) (lf 178127595274244)) (node (lf 70926084186161) (lf 1071941383105658906) (lf 70926084186161) (lf 70926084186161)) (lf 3162443))) (node (node (node (lf 9961593105864873598986) (lf 16107724912) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62125695688745) (lf 8855220865286147522584) (lf 62125695688745) (lf 62125695688745)) (node (lf 794649) (lf 806229005224329230) (lf 794649) (lf 794649)) (node (lf 16980599003) (lf 120956211920916) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957989897477251082) (lf 878300894926897196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 1144046255204073500) (lf 8120705081) (lf 8120705081)) (node (lf 8657838113) (lf 15570403464) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590897) (lf 130853695766576) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123708011454617) (lf 1080987068958376032) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 8486457131592242069548) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 990895281242079292) (lf 16846282987) (lf 16846282987)) (lf 3277089)) (node (node (lf 128105521225897) (lf 138550008840236) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925259) (lf 9372062987713613070400) (lf 1925259) (lf 1925259)) (node (lf 141303419314353) (lf 990882087370981412) (lf 141303419314353) (lf 141303419314353)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 8560118009301034123400) (lf 123156980039726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906611405) (lf 8412724220483030745172) (lf 15906611405) (lf 15906611405)) (node (lf 1007715) (lf 96766418878506) (lf 1007715) (lf 1007715))) (node (node (lf 927837191354310794) (lf 17046790270) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62126769446953) (lf 8265105198911463276568) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869851) (lf 127555362471950) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 8781641052375011262484) (lf 16846250171) (lf 16846250171))) (node (node (lf 981886983751221386) (lf 1035935128222482476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 7084306415907579953182) (lf 12416622745) (lf 12416622745)) (node (lf 15101321377) (lf 78074452721678) (lf 15101321377) (lf 15101321377)) (node (lf 70926889394241) (lf 8781650074967428808752) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123158188531864) (lf 1080989267981631588) (lf 123158188531864) (lf 123158188531864)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 14899282014) (lf 68727060930605) (lf 68727060930605)) (lf 3457321))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 136352327729216) (lf 59927477755949) (lf 59927477755949)) (node (lf 131956429406412) (lf 9298276032309361573990) (lf 131956429406412) (lf 131956429406412)) (node (lf 9224480056518695862450) (lf 12617613372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371656237060) (lf 1116999920173121560) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 483379) (lf 1144006672784883740) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 1062947929356861476) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768189) (lf 8707854079378573721626) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 52229017165847) (lf 1008905281906409524) (lf 52229017165847) (lf 52229017165847)) (node (lf 855787295844221082) (lf 8855392005370522796062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307766132963) (lf 1071938084302340116) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751841) (lf 1153049062720667740) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229436579) (lf 1144052856904466556) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 9150422825756193669166) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8855504637150434525356) (lf 1071986462813962348) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 139653010145376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 15570722952) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 1071978766501003358) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893319) (lf 138551552344092) (lf 10268893319) (lf 10268893319)) (node (lf 6936804533563976614036) (lf 864790088797028380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825498701855) (lf 1900723) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 990882084149346340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218043535) (lf 1026927930309902400) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 9297942731852075089960) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108016365787996386) (lf 846764700003172384) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3318163)) (node (node (lf 6912598055) (lf 16643981340) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 9150449850652492824628) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773255855) (lf 1153002877863591956) (lf 140203773255855) (lf 140203773255855)) (lf 3326269))) (node (node (node (lf 1155211) (lf 13087801408) (lf 1155211) (lf 1155211)) (node (lf 855780697969049742) (lf 864774695634042904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272537) (lf 135801498337328) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 8117261028144852451348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715631349897) (lf 783718703467708456) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 1144031961552699420) (lf 2023615) (lf 2023615)) (node (lf 9371950412022486253726) (lf 1153057310131617900) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105473) (lf 15972810794) (lf 2105473) (lf 2105473))) (node (node (lf 53328528777241) (lf 1117009268907638868) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135012671898730676) (lf 9298239969427482083368) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1080992019110461608) (lf 120955406614570) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244315)) (node (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 9372080998813587701818) (lf 1794253) (lf 1794253)) (node (lf 141303419363561) (lf 846764700271607840) (lf 141303419363561) (lf 141303419363561)) (lf 3342667)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342701) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 90068884532267570048622602) (lf 138550143057966) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989263) (lf 9150621005030519259220) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 122055186694186) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 878294296514854936) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 9150666008041444212760) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846135515) (lf 1112492471986126868) (lf 16846135515) (lf 16846135515)) (node (lf 70926889558109) (lf 87971265249306) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521691) (lf 864786795295408174) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 9150341752166807830558) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474209) (lf 990869992474640398) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926084087873) (lf 129754989428796) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15235080355) (lf 1117019164512288870) (lf 15235080355) (lf 15235080355)) (node (lf 17114325179) (lf 8486529189186280128556) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 17180983424) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 9372081028500401651824) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 14765097052) (lf 8121131093) (lf 8121131093))) (node (node (lf 810731505810817156) (lf 107212987154460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 1008900880973791260) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 15570722858) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 1153009474127347744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572614550798358) (lf 1144021519816441908) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 8412724190796216795166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705812644005) (lf 792718205939744794) (lf 134705812644005) (lf 134705812644005)) (lf 141304224555201)) (node (node (lf 99517413499013) (lf 95667712540696) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421857) (lf 9298023799943902789678) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 9530605582) (lf 1957999) (lf 1957999)) (lf 3408183))) (node (node (node (lf 747680011046158471) (lf 13087522846) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26941189316623) (lf 139653278580836) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 140749501956224) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 1153051256375214188) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 1008908577555300380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195679) (lf 17181892736) (lf 123710025195679) (lf 123710025195679)) (node (lf 2089087) (lf 120957285662756) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 1116998270033264704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 7084387486198430908456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789404901) (lf 90169080627236) (lf 132506789404901) (lf 132506789404901)) (lf 3162383)) (node (node (lf 15503532199) (lf 94568603549726) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 7896161328929044070458) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762365821102) (lf 792718206208180250) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3440961))) (node (node (node (lf 918828891447050372) (lf 14362894422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1116976278524887064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794709) (lf 135804451127388) (lf 794709) (lf 794709)) (node (lf 1153058410315186360) (lf 9445453623052120358932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828746454143238280) (lf 1026927928699289640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 1144037459110920220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 90169349832740) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 103365904662576) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756950164884652056) (lf 1008923973604081750) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 8412499018511429255212) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 130851011412010) (lf 7449976939) (lf 7449976939)) (lf 3490077)) (node (node (lf 128104447402121) (lf 105564659515436) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794255) (lf 9298113881832055013440) (lf 1794255) (lf 1794255)) (node (lf 16175194289) (lf 1062937482385784864) (lf 16175194289) (lf 16175194289)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695887) (lf 9372026969911710318676) (lf 1695887) (lf 1695887)) (node (lf 2023635) (lf 846773496364630064) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 774711497837576220) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967070875) (lf 999897533902471194) (lf 14967070875) (lf 14967070875)) (node (lf 68726792364093) (lf 1071941381091835930) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477269) (lf 1026927929101942830) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 81372987605012) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 15571058780) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528357437477) (lf 1135039056821846128) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 9298276000423524368428) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 1071977666720940124) (lf 139104127639725) (lf 139104127639725)) (lf 3359023))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 98417297653796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 15973056622) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 116561319460892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 1135001672419213340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008927827197329612) (lf 1112492473865175088) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304224653501) (lf 1044938478380875808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282383) (lf 1116999922454822970) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 9150666011339979096094) (lf 68723839311931) (lf 68723839311931)) (node (lf 1062977070778040484) (lf 999883788799164442) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303419248833)) (node (node (lf 8412526040113757855906) (lf 11543085084) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 8855446057362144362542) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 738671712144752660) (lf 69826438291503) (lf 69826438291503)) (lf 3359035))) (node (node (node (lf 83572078723204) (lf 13087637548) (lf 83572078723204) (lf 83572078723204)) (node (lf 91276186993368266130636814) (lf 138554572243056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135254360342678) (lf 135800424595488) (lf 135254360342678) (lf 135254360342678)) (node (lf 974935) (lf 8191093037137563779086) (lf 974935) (lf 974935))) (node (node (lf 2214797333) (lf 963857191004717086) (lf 2214797333) (lf 2214797333)) (node (lf 1515687) (lf 1135009369000722460) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 1112518865097424988) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 8707854084876131860516) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 1144019867797536832) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 9150449844055423057960) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789404841) (lf 990882087102545956) (lf 132506789404841) (lf 132506789404841)) (lf 3326223)) (node (node (lf 15503581351) (lf 117658348077086) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 9371900854828492554298) (lf 1728707) (lf 1728707)) (node (lf 70926084202605) (lf 999883789067599898) (lf 70926084202605) (lf 70926084202605)) (lf 3227973))) (node (node (node (lf 9961448981879698046982) (lf 15302418532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 7084333434206809341976) (lf 35737416622125) (lf 35737416622125)) (node (lf 696345) (lf 135805524869228) (lf 696345) (lf 696345)) (node (lf 8523833403) (lf 6936768486617095995412) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1135033558256893980) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 1147016) (lf 8657838173) (lf 8657838173)) (node (lf 70927023743073) (lf 122057602613296) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 106113677910169) (lf 1117010368419266646) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 8412580083304722071596) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 1062946278210371632) (lf 15906726115) (lf 15906726115)) (lf 3178785)) (node (node (lf 101716168319113) (lf 125355869110316) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 9150666030031676768320) (lf 1925315) (lf 1925315)) (node (lf 17248952557) (lf 792723703766319140) (lf 17248952557) (lf 17248952557)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 139650460008506) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079629) (lf 9150593984532266614870) (lf 16175079629) (lf 16175079629)) (node (lf 2056371) (lf 127555161129008) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 963853892469833752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 1035920280117379100) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725718605853) (lf 806241101328810020) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 8117414153830718210074) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280084) (lf 1135014320159031342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 8855220868584682405918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 990873291009523732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358904033) (lf 15839592556) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274414894044026257412) (lf 1135043458626453624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 7822230230848925761582) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091565) (lf 1071978766232567902) (lf 139104396091565) (lf 139104396091565)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 139652339056726) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 696341) (lf 103366106611772) (lf 696341) (lf 696341)) (node (lf 16712114405) (lf 1062970467734618204) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 125357412614172) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 954858784151683100) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232471756) (lf 1062947930162167856) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104664395965) (lf 8707854082677108604960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076311) (lf 954870336271843392) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860077) (lf 6641611585233067819048) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 1153006176130039834) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392)) (node (node (lf 8412526040113757855876) (lf 14362001436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 9298194936729743179822) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735783) (lf 990873291277959188) (lf 140203907735783) (lf 140203907735783)) (lf 3506491))) (node (node (node (lf 92369178402948) (lf 13087703092) (lf 92369178402948) (lf 92369178402948)) (node (lf 131404458762415) (lf 139654889193596) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 16577036330) (lf 8120885333) (lf 8120885333)) (node (lf 2023639) (lf 8191147080333092323342) (lf 2023639) (lf 2023639))) (node (node (lf 88520954929289) (lf 1116999920575774750) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 1080980466318344220) (lf 1466535) (lf 1466535)) (node (lf 8265145767599913156766) (lf 129757942800492) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 127555160375338) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 35736342749209) (lf 1026937276360065108) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 8855392010868080934952) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835899561) (lf 1153011673688178724) (lf 136904835899561) (lf 136904835899561)) (lf 3277077)) (node (node (lf 10920724719606218145828) (lf 138549069316126) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 9298239979323086733370) (lf 876635) (lf 876635)) (node (lf 13577380161132323242032) (lf 1153006176398475290) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3195211))) (node (node (node (lf 81605370723245044522893318) (lf 16644137080) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62126769446959) (lf 8265006119719660945432) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967193) (lf 98415820488718) (lf 8120967193) (lf 8120967193)) (node (lf 16980598971) (lf 122055723565076) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 864785695783780396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 1135043453861691420) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 129751768432748) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 140749300564016) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 105563922088088) (lf 1117015862219309152) (lf 105563922088088) (lf 105563922088088)) (node (lf 8523341871) (lf 8855392013067104190508) (lf 8523341871) (lf 8523341871)) (node (lf 1126030764565946594) (lf 999902480496836668) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227941)) (node (node (lf 128104984289417) (lf 139649520484396) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478226382986) (lf 9372081002112122585152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16175145137) (lf 999889286625738788) (lf 16175145137) (lf 16175145137)) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 125356003328046) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738445) (lf 9150593983432754987092) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 103363488743466) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 17047249022) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678124) (lf 8855401009271242670104) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087579) (lf 1071955127135223822) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 8781650059574266019860) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539877081226) (lf 1080958477897957420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 7822176178857304195102) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 792711608869978126) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926621089889) (lf 1071984266475061296) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 2885984291) (lf 1117018065000661092) (lf 2885984291) (lf 2885984291)) (node (lf 17114341567) (lf 9371909854331165917228) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 1900680) (lf 68726792429613) (lf 68726792429613)) (lf 3522857))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 138551351017536) (lf 59927477723173) (lf 59927477723173)) (node (lf 16107962574) (lf 9372081023002843512934) (lf 16107962574) (lf 16107962574)) (node (lf 2007157) (lf 990895281510514748) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 1135014318682636312) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 783720896249823260) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 98418102239274) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 8781650062872800903194) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52229017165839) (lf 1026927929504596020) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 9150539910550412492830) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 128108474425509) (lf 1153002877595156500) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809)) (node (node (lf 99517413531813) (lf 10200776728) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 9297996778346138517550) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9298240007368015970476) (lf 1153051256106778732) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473717))) (node (node (node (lf 11208302727) (lf 1138716) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (node (lf 120960574963860) (lf 16577790088) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549813) (lf 129757942481004) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 774706006654812190) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 1135006070465789980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 2023656) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 96768029491236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 6862999535715749363752) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266394278) (lf 10738532384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 11342766243) (lf 16912449564) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 9371810779537410097204) (lf 141300197630113) (lf 141300197630113)) (node (lf 9372026984762366017742) (lf 720660612170121242) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3350935))) (node (node (node (lf 1171595) (lf 14228217940) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410598) (lf 954846689523630104) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 991319) (lf 135802303643708) (lf 991319) (lf 991319)) (node (lf 9445854497302812360888) (lf 6493974571253223391252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 864783496760524840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1368215) (lf 1080987063388209180) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 78074721927182) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 1062970465587003434) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53330676293661) (lf 1135023663659057236) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135012671898730668) (lf 9298275998224501112872) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1117020816129425576) (lf 122054918258730) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277083)) (node (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925325) (lf 8265096213702441074752) (lf 1925325) (lf 1925325)) (node (lf 16175194345) (lf 10738565152) (lf 16175194345) (lf 16175194345)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 116560312827956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731087) (lf 9298194957620464107604) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 15570403370) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 774702708119928856) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 963857187447488540) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832853147) (lf 990890334245060628) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492573) (lf 1044923084815204378) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 878307492130979886) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416524441) (lf 6420241643651337650206) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 1062927586512699406) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002361) (lf 130854501072956) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1017911383462019235) (lf 1135033563021803622) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819226783) (lf 9150611975841031946284) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 999920072682881116) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 125358553464916) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 9372081032898448162936) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 14899314782) (lf 8121131061) (lf 8121131061))) (node (node (lf 954846693886673028) (lf 107213926793244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 1026915279751708700) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441811996) (lf 129754385449002) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 8191147090228696973344) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614550765582) (lf 864793392365174842) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 8855446048566051340318) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 846761401468289050) (lf 134706081079461) (lf 134706081079461)) (lf 141303956250849)) (node (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744829) (lf 8265096203806836424750) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826572574823) (lf 990869992743075854) (lf 69826572574823) (lf 69826572574823)) (lf 3424567))) (node (node (node (lf 92919001325703) (lf 11275427880) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060943) (lf 136354877866086) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283796) (lf 98415821291534) (lf 134155184283796) (lf 134155184283796)) (node (lf 991351) (lf 6051198666989325418510) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 837756401438113822) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1026922976333217820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 999920075568562268) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 122056797306916) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140627843104910) (lf 1116999922857476160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 7822257249148155150376) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835916005) (lf 792723703497883684) (lf 136904835916005) (lf 136904835916005)) (lf 3211535)) (node (node (lf 11745419427) (lf 95668115193886) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 8855392020763685584954) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9372026984762097385646) (lf 846761401736724506) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3522881))) (node (node (node (lf 112161729912970) (lf 15033524320) (lf 112161729912970) (lf 112161729912970)) (node (lf 1071961176664227982) (lf 8855148807692109463576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967253) (lf 135804585345118) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 8191093040436098662420) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 1080956278874701864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 1080989262411497500) (lf 4362543157) (lf 4362543157)) (node (lf 8657838175) (lf 9396355114) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808625) (lf 8117414165925346115632) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756967207516225564) (lf 1026938375871692886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 8855220876281263800364) (lf 4362592315) (lf 4362592315)) (node (lf 7315742763) (lf 11812274224) (lf 7315742763) (lf 7315742763)) (lf 3522845)) (node (node (lf 101716705222821) (lf 116559775957036) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 9371900858127027437632) (lf 1925327) (lf 1925327)) (node (lf 141303419347177) (lf 1071944681640542240) (lf 141303419347177) (lf 141303419347177)) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 131953878499386) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 9298276022413756923988) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 11812306992) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 864774700667502616) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 837761893560287260) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 1112511164086730778) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419772) (lf 6936768489915630878746) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521685) (lf 1035935128356700206) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064422427) (lf 8264916051025648255006) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772459235) (lf 792714907404861460) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969585) (lf 130856648556636) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 55528894308389) (lf 1135039060579942512) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 9372080991117006307372) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091621) (lf 1153042460013756508) (lf 139104396091621) (lf 139104396091621)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 135800692998180) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 17181016192) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813060) (lf 117660831105052) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 1144008871808172060) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520916) (lf 12013928496) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224522429) (lf 15570567200) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606352326799) (lf 1135009370007896122) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 9298239963929923944478) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 127553684701210) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171700928)) (node (node (lf 8412490009117514285188) (lf 11677319196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 9150611976940543574062) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332567638062) (lf 792714907673296916) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391803))) (node (node (node (lf 92368171745412) (lf 11678081070) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943850287122169894) (lf 139654083887216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135254830145686) (lf 98417297686564) (lf 135254830145686) (lf 135254830145686)) (node (lf 2040055) (lf 990869989521440782) (lf 2040055) (lf 2040055))) (node (node (lf 10330428900450345598996) (lf 1008893187278503966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 1008911876090232860) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 135805257105502) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 11811553322) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18144022470681) (lf 963886881576763476) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 9298023796645367906344) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835915945) (lf 999889286357303332) (lf 136904835915945) (lf 136904835915945)) (lf 3178773)) (node (node (lf 15503515783) (lf 123155906297886) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 9150620990736868098106) (lf 1859779) (lf 1859779)) (node (lf 62129856946225) (lf 127553684733978) (lf 62129856946225) (lf 62129856946225)) (lf 3260741))) (node (node (node (lf 9961593097067773902854) (lf 15436636262) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688749) (lf 7822203197156533583896) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120868889) (lf 130853897338990) (lf 8120868889) (lf 8120868889)) (node (lf 17114833147) (lf 8117360107336654782484) (lf 17114833147) (lf 17114833147))) (node (node (lf 85231410240267290920763402) (lf 783720902490964012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 1117024657037197340) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 120955675410524) (lf 6510321697) (lf 6510321697)) (node (lf 70927023743041) (lf 15570698288) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123705863954585) (lf 1135024766928781398) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 7896161321232462676012) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 1071953477465129008) (lf 16846266603) (lf 16846266603)) (lf 3211553)) (node (node (lf 128104447385737) (lf 131952938975276) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925339) (lf 9298239982621621616704) (lf 1925339) (lf 1925339)) (node (lf 16175177905) (lf 846766899294863396) (lf 16175177905) (lf 16175177905)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 116561118134336) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406412) (lf 9150666042126304673878) (lf 131956429406412) (lf 131956429406412)) (node (lf 1859795) (lf 1062946278478807088) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1008889888743620632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880040) (lf 1080956277062172700) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057749) (lf 12013830180) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 1044938477978222618) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 1144021519413788718) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 9297942726354516951070) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 999880490264281108) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 15973810286) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 95119098552483) (lf 1144050654123114616) (lf 95119098552483) (lf 95119098552483)) (node (lf 96716463925156082222497824) (lf 9150395804158429397038) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104127590573) (lf 1153043559525384286) (lf 139104127590573) (lf 139104127590573)) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877965025444) (lf 125359358771296) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241820693) (lf 135802303610940) (lf 6241820693) (lf 6241820693)) (node (lf 16712114389) (lf 1071977666989375580) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838725143) (lf 131954482479132) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 1026916379263352860) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 1112518862144634928) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 9445723845626832846880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031887) (lf 963875882702389312) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860061) (lf 7084333443002902364200) (lf 68723570860061) (lf 68723570860061)) (node (lf 13208400242012121219110) (lf 738678308946083872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482761497348356702400)) (node (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 9298239972726016966702) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735759) (lf 127553282080788) (lf 140203907735759) (lf 140203907735759)) (lf 3522875))) (node (node (node (lf 122891) (lf 12483387450) (lf 122891) (lf 122891)) (node (lf 131403519221903) (lf 711652306021744664) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 96766418903088) (lf 5839167513) (lf 5839167513)) (node (lf 2039929) (lf 1044931880103051278) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1134993976845107230) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 1117009263874179100) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194654) (lf 130857454428270) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099733975230) (lf 1062946276330831914) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53328528793625) (lf 1035944475614822484) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 9150539916047970631720) (lf 139100905971885) (lf 139100905971885)) (node (lf 136905372803241) (lf 96766150443050) (lf 136905372803241) (lf 136905372803241)) (lf 3490073)) (node (node (lf 1333096278779019300) (lf 139648580960286) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1486246157188972554) (lf 9372026955618059157562) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 141303419363565) (lf 738678309214519328) (lf 141303419363565) (lf 141303419363565)) (lf 3244363))) (node (node (node (lf 113811198697607) (lf 16644595832) (lf 113811198697607) (lf 113811198697607)) (node (lf 35737416605737) (lf 7896161310237346398232) (lf 35737416605737) (lf 35737416605737)) (node (lf 991257) (lf 846775145766289422) (lf 991257) (lf 991257)) (node (lf 17114816747) (lf 15570468884) (lf 17114816747) (lf 17114816747))) (node (node (lf 837756402512576650) (lf 954870334929666092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120639513) (lf 1144050653250650140) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490653) (lf 130851280060526) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 8191345257408394657840) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123156108132504) (lf 1117015865977405536) (lf 123156108132504) (lf 123156108132504)) (node (lf 8523341855) (lf 9150539918246993887276) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 127555966402620) (lf 1941613) (lf 1941613)) (lf 3309861)) (node (node (lf 128105521160329) (lf 102266258800686) (lf 128105521160329) (lf 128105521160329)) (node (lf 1810637) (lf 8265105231896812109908) (lf 1810637) (lf 1810637)) (node (lf 17248952497) (lf 127554355822628) (lf 17248952497) (lf 17248952497)) (lf 3457383))))) (node (node (node (node (node (lf 286727) (lf 3260781) (lf 286727) (lf 286727)) (node (lf 90067113590792198824411146) (lf 131953073193006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480269) (lf 9150611997831264501844) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 1146922) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 107212584484888) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 9150548914451132366872) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967087323) (lf 1112477078823108628) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 8781713109969049321492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143888236565) (lf 1144008872681259052) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 8264898036627138740254) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 846754804398522382) (lf 17248821469) (lf 17248821469)) (node (lf 70926621089857) (lf 122058407919676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11208532131) (lf 1135032463510175844) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 15838806124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 139650862661696) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107962572) (lf 9298276037806919712880) (lf 16107962572) (lf 16107962572)) (node (lf 8389599349) (lf 127555966435388) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 1144021517937393688) (lf 99516071190661) (lf 99516071190661)) (node (lf 1532083) (lf 837764092583575580) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 1466410) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180221) (lf 9445471644047699640352) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915351) (lf 1080971125033140276) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 9298113863140357341214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497681061) (lf 738675010411200538) (lf 130307497681061) (lf 130307497681061)) (lf 141304224686305)) (node (node (lf 95119098552453) (lf 86871619387416) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 8412580084404233699374) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9298226494919463764140) (lf 1153052355618406510) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 1597468) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 136354743648356) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269653364884) (lf 129754385678444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 130857454108782) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546515) (lf 783713205909569566) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 864793387331960860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105785658228184424664121374) (lf 15839158380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9335178535360133824700) (lf 8117360116132747804708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7010483411371519295630) (lf 1080969473014235200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570745373) (lf 7084360464600666636328) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108013067185963174) (lf 990879888079290400) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3547567)) (node (node (lf 11745435815) (lf 17046683676) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 9150449853951027707962) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9372026984762366017710) (lf 738675010679635994) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375425))) (node (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 1071953480082833550) (lf 963853888912588824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 712729) (lf 1466508) (lf 712729) (lf 712729)) (node (lf 1153058410315284664) (lf 87970862596116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 878307491728326696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2023591) (lf 1117015860944044060) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 81373256810516) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841393) (lf 1071977664975962154) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135011022429913260) (lf 9372062974519473537064) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1117024664621465768) (lf 15570370602) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293467)) (node (node (lf 97318121824393) (lf 95669054717996) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679499) (lf 8855392024062220468288) (lf 1679499) (lf 1679499)) (node (lf 132507192074417) (lf 990879888347725856) (lf 132507192074417) (lf 132507192074417)) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 105565599039546) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 9150666041026793046100) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 129751768203306) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 878296495538143256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 1008893184392282140) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070931) (lf 1153057304226037780) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492541) (lf 8707583863400931000346) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 954870335063883822) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 7084324430306089467934) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 693635715602530324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002353) (lf 140750105870396) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351717) (lf 1117024658312331376) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9371972904725949218860) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 127558113886300) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309867))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 130304812916909) (lf 126458065109076) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698602707) (lf 12013633672) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 1900684) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250813074) (lf 95666840125468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 1080958476085461020) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218709) (lf 130853897093162) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 8707655924293503942688) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357615247) (lf 1008908580441292858) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 9150611968144450551838) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611234) (lf 10335879194) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250817)) (node (node (lf 125906229436549) (lf 116558433779736) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 8855392014166615818286) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856897071) (lf 693635715870965780) (lf 62129856897071) (lf 62129856897071)) (lf 3506487))) (node (node (node (lf 92919001325701) (lf 13087604776) (lf 92919001325701) (lf 92919001325701)) (node (lf 25841409253391) (lf 138553901154406) (lf 25841409253391) (lf 25841409253391)) (node (lf 135254830145746) (lf 98416626597914) (lf 135254830145746) (lf 135254830145746)) (node (lf 1040503) (lf 6493947546356924235790) (lf 1040503) (lf 1040503))) (node (node (lf 7895918115861830975622) (lf 864777999202385950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 1080966172666970140) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 1112511168515915868) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747966) (lf 15570599972) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843072142) (lf 1135012668542779456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 9150422822457658785832) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608659625) (lf 846766899026427940) (lf 128108608659625) (lf 128108608659625)) (lf 3260687)) (node (node (lf 15503515811) (lf 102265185058846) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 9150539925943575281722) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372022478413690945710) (lf 10335911962) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3547567))) (node (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 6420241640352802766872) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 15570722956) (lf 6510256153) (lf 6510256153)) (node (lf 8523849851) (lf 999880487445282836) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635262088) (lf 1116999921246863400) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825639465) (lf 1135032458745249820) (lf 3825639465) (lf 3825639465)) (node (lf 6510338081) (lf 96766419599408) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808609) (lf 8191201142220318539824) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516225560) (lf 1080981571400237142) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 7822257251347178405932) (lf 4362592303) (lf 4362592303)) (node (lf 7449960491) (lf 990888684172312624) (lf 7449960491) (lf 7449960491)) (lf 3359007)) (node (node (lf 97318121808009) (lf 117659287601196) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695883) (lf 9150593972437638709312) (lf 1695883) (lf 1695883)) (node (lf 16175177961) (lf 1153009474933358624) (lf 16175177961) (lf 16175177961)) (lf 3342685)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 136351925076026) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972559) (lf 9372062998708729348180) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 990888684440748080) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 954855485616750620) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846119067) (lf 1112485875721568288) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 8117360110635189665818) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384602653) (lf 1080959577409585198) (lf 51131384602653) (lf 51131384602653)) (node (lf 94902964506261946789871642) (lf 9371720695450234617886) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15369789603) (lf 846758102933405716) (lf 15369789603) (lf 15369789603)) (node (lf 141304358969569) (lf 15571075166) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894341157) (lf 1144046259834699888) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 6862999539014284247086) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057823917) (lf 127558248104030) (lf 132507057823917) (lf 132507057823917)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 761941) (lf 12013600810) (lf 761941) (lf 761941)) (node (lf 7852433461) (lf 999920072951316572) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 123154631229468) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 810743593928343580) (lf 103916265447573) (lf 103916265447573)) (node (lf 1135030266232520908) (lf 1112510066051481648) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664527069) (lf 130852622024736) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365609119) (lf 1135014320964337722) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 9372080983420424912926) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 1062934183582466074) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171569856)) (node (node (lf 8412526037914533249156) (lf 12885426204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 9371972905825460846638) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735787) (lf 846758103201841172) (lf 140203907735787) (lf 140203907735787)) (lf 3440955))) (node (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 138555109113976) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 135800693030948) (lf 6510272597) (lf 6510272597)) (node (lf 2089207) (lf 6936768483318561112078) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929301) (lf 1080950781316562974) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 1135012667535654940) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 1112519964743286878) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 990888681219162154) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749213) (lf 1008922874092453972) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 136905372803301) (lf 1062939681140604964) (lf 136905372803301) (lf 136905372803301)) (lf 3195157)) (node (node (lf 8486285992611741450374) (lf 131951999451166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 827477) (lf 9298194943326812946490) (lf 827477) (lf 827477)) (node (lf 70926084202545) (lf 1062934183850901530) (lf 70926084202545) (lf 70926084202545)) (lf 3293509))) (node (node (node (lf 9961593105863866925062) (lf 16107266160) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 8264925054926368129048) (lf 35737416622121) (lf 35737416622121)) (node (lf 991329) (lf 140754065391744) (lf 991329) (lf 991329)) (node (lf 16980599019) (lf 8191147083631627206676) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590831888008332066826) (lf 878297596391964716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 1135039055815114780) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 122055187038302) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 129754184122416) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454623) (lf 1144031966183538774) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 8265096202707324796972) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 12617580604) (lf 16040943843) (lf 16040943843)) (lf 3244321)) (node (node (lf 101716705222793) (lf 136350985551916) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794187) (lf 9298276011418640646208) (lf 1794187) (lf 1794187)) (node (lf 17248952553) (lf 11007000612) (lf 17248952553) (lf 17248952553)) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 123158187999296) (lf 33538393350181) (lf 33538393350181)) (node (lf 15034073292) (lf 9372081014206750490710) (lf 15034073292) (lf 15034073292)) (node (lf 1859763) (lf 1071953477733564464) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371656237074) (lf 1026927927625547800) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475564863656) (lf 1116985074618007580) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332555767837) (lf 16577232932) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768237) (lf 130852219371546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022454287) (lf 954870335466537012) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 8855301933377975222302) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693605) (lf 127553282048020) (lf 7315693605) (lf 7315693605)) (node (lf 141304358772929) (lf 130857722298476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517145063587) (lf 1144050657881211000) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241712) (lf 9297969756748374245422) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298240007368016167116) (lf 129757942448236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 136354475212896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 1466504) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 1153042460282191964) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893331) (lf 136348770959388) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460757) (lf 1135002771930857500) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825498701911) (lf 1112519961656279088) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 1153049058694135840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218076303) (lf 963877535526600768) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 7822203205952626606120) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777123) (lf 87970057371680) (lf 131407277777123) (lf 131407277777123)) (lf 3227907)) (node (node (lf 3154452519) (lf 15301640220) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 9298276001523035996206) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735727) (lf 1062930885316018196) (lf 140203907735727) (lf 140203907735727)) (lf 3178813))) (node (node (node (lf 221195) (lf 13087752250) (lf 221195) (lf 221195)) (node (lf 131403384938639) (lf 783709901133414424) (lf 131403384938639) (lf 131403384938639)) (node (lf 794711) (lf 98418102992944) (lf 794711) (lf 794711)) (node (lf 13872528070710259515448) (lf 120955809267726) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349909) (lf 1144001176099864606) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 1135023662652096540) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161129118) (lf 135805659840622) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881518900173848766) (lf 1071953475719790634) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53330676293663) (lf 1080980471888609364) (lf 53330676293663) (lf 53330676293663)) (node (lf 864795044787683500) (lf 9298113868637915480104) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1117024664621465828) (lf 103363220308010) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162395)) (node (node (lf 1333096279248805926) (lf 94569274638376) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695949) (lf 9298276008120105762874) (lf 1695949) (lf 1695949)) (node (lf 16175194349) (lf 87970325807136) (lf 16175194349) (lf 16175194349)) (lf 3260747))) (node (node (node (lf 927828394254614662) (lf 16912572540) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695672361) (lf 8265096191712208519192) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 990890333842407438) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 130851816718356) (lf 17114816731) (lf 17114816731))) (node (node (lf 981871590588432522) (lf 1008900883859898412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526453) (lf 1144052852273938460) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 140746884710528) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889525345) (lf 8707854091473201627184) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 123158188531870) (lf 1135030264486920288) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575611) (lf 9298113870836938735660) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 1071960074534895676) (lf 68727060930661) (lf 68727060930661)) (lf 3375401)) (node (node (lf 6789194545579406164104) (lf 105564793733166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1941709) (lf 8855401042256591503444) (lf 1941709) (lf 1941709)) (node (lf 9445818464107210014896) (lf 1062939681409040420) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p23039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1947e484d902923f9446988d508c622227e4cfc91fd600840a983f707ce0fbc7ed84df1fca2354444841d0e5e11ec46c4fdb80ce01941c180cd028d3f26010868902a60fdc03383ef00ca22540a48fd909b2196c0668fc91f971cdc39c85f71f433e843344fc98cb638847ed8fa18c16114a44ac89512823f2444e48959f423f2c44a4fa182ce3e827f0c55d1fc13fbe26b88609fd700840a983f707de388440e84df1fca235437488de9fcf0e1438e83ce9c9f054c033806502923f9a1bec3f707ce211425b887680430df4010886086fb393c1be884502aa21021bec3f706fa054c7f583cf070a0b8c1708e210d120f9c074884510ee12e42208667110721ec37288829fd70df4710830b0612393c7f2887b10821b9444184cd1fd311a44344e4f9fd621221bec02106fa218243bc06700c63fa46e5437d8e621ccc38f86e31fd62124441887710f6393c327837d0cde189c3688835107220dc41688290f6a3fbc7c6884510ba0cf418dc2a301e60c6a7f7c32d0d2e1a542c18851069e211442e810b1fdb0a8c18d4feb8042054c03380650292133c7f5886910c20e0c398814710f6030423488409fd7054c010881d10c13f660338065109b0b541688146903b019c0328fd88043054c0108e210dd621347d788828e2f21643718fad0e2e233446c83330c9a0be4313839f0f96207c40e865e90b30db41b988cd1f5a237a010c6e310b200840a988491f5e3fac420816110893fae441866f0c9e019c0a98065029212f403180c1028e0dac1c4885d0da20a8c1998845107220b43da831b1fd3042c70b4fe3906e20d242cc11d109b0e4c7db40218042003c7f18fe909fa38847e687010dd61bf443b888310f6195c1888f630cce15742ab863f109a06dc4388859032a3b127f4cfe31fcf21247f2c06700ca393c74c811f1cb5393e0338065024204947274fe382a6019c0328faf029213f471086eb11053f8632a830f0cc93f7e242812901ed3f7617083ce9fb7199c2264fd987060f3c16a81469e4f1f1c7934fd7819a3f5621484529c43018c7104fd3871a098c7e8c2e5028d3f3e1f383ef08393e760328f9c9ebf1f343e7883289af054c03380230042003c00b83ef00ca3f3c0a484d70722051c7af886d02ce21027e7c84902be21b27e6c84902b621023d9c8370f653f2e0af88889f93056c0b388d49f6f21147db88489f8f154c7e14fc590c221ec37888829f87072c2a34fbf87023efa7e0cf9505653e1e32a830f1f0d3efe0e3828d04c53ef632a855b0cc93eee1c183ce9f4f195418786390aba19927cbc6411f2d3e7e183838505320f22226c44d1f3e3e9a7dcc1191ba13eb61c58fac85670a841594fb782ae21827dac09311913ece152835905fe19141634993906e20624a3c9930dfa1be44a3499393261c1c4a74fb190fe1bf44304f9b9f36077a3c1c8150f053ebe033806509a605227d6c0671f570a9c340832a9f53377c704810b1b91166e2cd86c49f4f254c38489809f4b1f2c7d1c81f10393e860ae88ce85970a941654f9f8dde1bc44a04f9d8b7e099a7c6c067054e3e327cdc783102a20827ccc2a505fe0b1a7cbc5950d813e563d0881a829b03041c1814682930524170814c9f27043c6e24f91904e1dd27c0c3911f013e3e32286c28e8f1d1c3e64f8d86fe0c8a7c0c06700ca03347c047fd902a1ff27c4c6550c763e2416986649f17195431f83050cc93e2628985468f4320b43d047a98d021b723a4c7490f520b323fdc8370ff53e1e31c8664902720544094f858c360baa7c1c54105d51d7632482c88e8b1d143ae4f8189ae05427bfc2a70cae1a043114f7d854a0b12164c2a5059134160328d051aba09446ba4f6180c63d847bdce031ef3086c70e499d93322674375894a9eef0dd4102867106330a8c18c4f6180c637ca134c6750db5099e13382df04d11d6e3ea880f0eb53d0621484488d93123407f42c3854a0b0a362c6c90c0e1b1229cc2a706450e961b783a5059a3d043e345338caa3d821e8c6070c32111a077c5330c1214e2073c0ef05aa039a1e6c3d105a20f325f9cbf3184e1bac6144f758e3e0e1436e4f7380763cc27b8c0eb1ed3018c7b44f6f81da04dc17543c187820ec4175423780c608dc203803b00d53db640287d3902e1f4a7b5c4051ed300e4034466b8caa0c3c335444d933a25ec37b894a888b1114305844c9ecf181c30c84428f2b20543ca4f5f818202fc26d83f700552a067af8a81150e115c5444f65815211227b1c3110cd53d8618886689ebf29f4541845b14fd29f6230846d14f93d7603280809e63018c798420980c208223c3c8250f0d1e3e40787ea8e871d0c3c74f5b8ae20fea7acc5f508451df63f9877c9eaf1044209826c8f13209c3c44077849a01da799cf330f113d5620984209ea710442f284209ea315bc12482089e9f18e4333407780ba01da7a6c01b00263d2e0fd80549e930c241e74f478baa16227a2c56d0b113d0e166879f1e8320dc3d44f3f83de015279ec1f500a93cee1ff85df1e731044210474b904a1d2a79bc0db05d53cd6412875e9e67209c3a64f31880201aa3bdc8170ef5109e2098080884b10941ef84269e5f127431886969e5b19640e582ea864f0e2c34083269e57074c2a44f29818a11420f4c1f903d20baa793c2ed065e0e7a792c5110a79069e0ce81a70055) (q (ReplayFast.packedGroup 6 0x1cf446382bb01ae0e241b2823f071a0df42f685dd089a21521bec1671092207403180211bc21cf446382bf0749093e37886fd1341035e424881d02ce018c0108de10e7a231c15f80d707490546333894712962664380898e81af212440e816700c600846f0873d118e0aec1278365047e0194033815101ae0b9413180cd057e0fe41f383ef0be6167c1be85c90a2614d42a688b686fb207403180210a16378439e806500ce054406b837d003e003c05682e91ece1b821bec849103a059c03180211bc21cf446382bb049e0d9411f806500ce054406b82e504c6033417482bf002e17b433488b6802f0fe4007801707de172c029837c849f019439e806702a20b9413180630042378440e884902ce231c15d83f907ce0fbc7d68351049e172c2d28f61120e241447a85b11c3d093e0b38849103a018c0108de10e7a231c15f824f074b38844548910849f059c424881d00c600846f0873d118e019c1a8806502a2035c1728263016e0aec3718c6118ba36a4701824f1ec217b42ee8201001e005c02b837c849f23ec44688f505ee093c1d248c780ce003c00f806506c602ac1c480d702a11cf603180211bc22074424816700ce04dc39e860d0c0e0afc19583628e7b018c010850b1bc220740b3873d0caa199c282818301ba21fc43684a11add220e2fb84228e7b018c0108de102ce1cf44888e208e7b018c70180651b52059c282873d0e6e3e743698e1f04a22152285c81d02ce00841fb83e7096e12e4220850b09fe13f42698c97118d142e1f383f70972207422084b702ce019c03281490a16388449e815105c60e44441493d9c42059c17486671221207645f816700420fdc1f3806300ca37846318da91b6a043c70b84b7097213fc2858e191c4204a440e891092470b541688150903b019c032863d0cce0b54168830502a20c4440e49119f6221ea469c8cf11ba1bf446c48c79c42220e3338fc48fc71f8c1ee4849917e00840318de107ce0fdc03188c7097212dc4418167001e007c03284ff0a1638844698e5719663bbc739812908823ec4424887b02ea199c18280aa91a7059c033806300ca317c6d48e031c320c540948911068a237446989349223019c467892d11a70e2419148c79c2e044470948bf80ce018c6e548af870a0f22454c6550ccd2276055844691130d5c0554883821a384a40ecfb511110df6682885482cf21fc1be8e2102ce0fe41f3806700c6003c00f80651b9636a4701881d0a0614240bc81771c32385c09486910d1a22a47098e1d021e36d4055834d06ae233446285a5040a177c43bc267118d207643f837d1c420f9c1f7842300c6380c0328da907ee0f9c25b8e170d1a38742ef82671c3e094448884a1115d0df60b383bd1f1a21fc42e837d10da21fc1fb83e7096e2114250833d1dd90df67c6885d00ce05dc4228849067a03cc74a416787f20fbc032837d10ee2074399816704ce0e04420c26303a617120b3c02100ca394475483f907de172c0b3481d8042019c7448e21103a220c1e7837f10822122441c37d10ee0c2c441887e90ef3eb47d7887710910df601080651ca2019c744837d02523ab444d8fad10ef00840338e8910832174079884486fb00840328e511d52019c4248149103a135c44d86d302cf21541288eb0804321040b3815306fa21dc010816702a61c4c44d8e4e86fb0df4010c02110fe21040b381530e5621de40e88489083059c0108153001e007c7f2884502b2055443b887f10da210427e84af06120f341e7835905c202cc074489b87ee0fbc26f8fdb09b1059e010816710fd21a64c9883490071d3436ac82710051136032889a82cf059c0a98fb71fb21b54226806700ca0fdc0a483ef09b203340a3838906d612f4434889d117e11dc4a548bf82ca11dc45f489d928224bc4bd89810ce6193423e84710da222744ab883501d202a441b8f27124521a60b381531f6e3f6436a844d1c420fbc1f3872108451136371886108991b56010887f0daa3edc033815300ca05242678fd902ce21a47108723116f21ec7f4884090d31b8c7e288618caa3d3a36ac1671f6e054c03380650182051c010887f05c6052436a8e2109fa21dc42246d58dc605347e244d780ce01947e9416789ae054c7f78faf0042059c38885011fca237226bcfef02a63ebc7e6886082cf054c0b38faf0cae0084424887f1fca13340a6887b08ca21a20b3ce2109f2135c4a0414d86223d3a010c0210daa05344a084d70daa00840a6894102a6059c7e7868907ee019c1f780651302234c37581491fb203040a38e2109b20b8c2fb8fa10e6d05360a9802102ce3f3c0338065116e1c740a688d38daa00841fb83ef11aa137c7f248b782ce0c240a983cf070a3faa36ac97102ce0084344815307ee019c1f78065116e05247ec80c1028e0b8c36a83831f96136245bc8b700420fdc1f383ef00ca234c26f841d0bd2099c46384ef1e063b641288e5a91a722dc01083e707de107438a847711b122de01083f707ce0fbc0af8fe509be25ac23b894b0e2a10720b3c02107ce0fbc46981671f02225449e88b712e313e471048b791a600840b38f81113a23540aa88b692d70f9c1f7893d8e3a107244dcedb1cba094478241678042059c4b584671139059e0b3845f1135059e469816709f211ec2318e2112e21c6449e48d38042054c1fb806707de) (ReplayFast.packedGroup 6 0x10443e04505882a1412413c4151261209620a88be903f1054464481780be3f7a40ac2131ef11fe63258f648fef11ec53e420780c2081a106c06104191fd63288f248a7b194429e420f80c2083a105c06104151b460308f50863b0a8c18e431785460c5a32fc64d0cbd193e32786d08d9f193c36740f580be03d207dc05f01f503e602f80f881ef017c07b407980ba01e2158c2a1056101ce02e807280f7017403d407580ba01d23e7c2a710ed1f1620b8b508e6f105439b47bd8f9e1ef23c2c7cf0f091db63e7876c8f57207c3d547c38f8a1f0a3c8c7c50f211da63e287688ea71f143a947d9904e1f623b5c7f50ed51f8640a87f88fbf20b441547dd905a1fda3dac82d0f691e4e41b87928edf20dc3b7473f902e1cfa3d6c8250f590f763ef83dc8fb71f741ee47d98fb60f723d7c7e107b91eb63ec83dc859b1ebc16647ab8f5a0b323a0c7ab0599002e3a0800a8e7f1cfc0054f2780ce01940a44f0580d20f8c07f414d8caa053206bc37b01ad3c0e32c8fc29ddf19647e3432388620c8a134c65704d13bb61878fbc8a9b15347c4471d8e3a3e7a76dc6571ee91b2603386c89db319547b1410180ce040207ec06701f9040e0338102820b019c08246d98cae1b62195c2a706550ca615383288db7195c36d40ff80ce03fa219c3d3086501b6031806c8cd3195433446658caa1992331c6550cc51b7e32b86de811f0aac04742c7854a0b1a2a3c6590a8d3ac632c8f2a8a9319642a445438cb2150a28dc3d50a350636154818c80ff019403f442780ca109a035c06300d501a603180689d5b196c794444f8cb6113a228c65b08a1115632d84548103106404045458c2a1512754c4130db91c863908fa69d2b00dc79f4e1f8916387a739c0dd006a014a408c3df07d612ca3f9c7f31021397636685b49caf010c72b4e5b875e096c14e4e57808a0baa728c063080a01a2424c063080a212202dc1fb00b30164006805a9c9f0ff4283842283771a4c25441b38376004c0d9408180ca012412f80809c4304e41754e1f8912188a709c1fd05d51cee188873a8ecf1d0c3b347b1859a1f3c3d8488d8e72223439d4761904e1d823f3cf910fcd37162b485670a2615225a8c065092604fc5a84da99bc637340858e249a0b10042104cb38a06107a630c3d307f5203e10b8e048d47019c3514327854e0c9a3f5c7eb101e1f5262ec48709652d4607f801900fd2d2671b81111ba5288e33f824e941f1a4c2c545058a0a0f8c498499d8a0610924c9c0631ed5263e43b84b692af0e0c4ab814e9303260408481171ba126066f381111b8925ee18a8a0e92e3289c50f86ef1445020e04185bf09bd25ae27b84a892af0b541e348cf8c46233c1ea83fa92a71de40b4494f872a0a123cec7c50f39252e00d81b4928f1ccc55747718fea1dc24a0c245023a233249ec4f5094d0e9e06083a6926b13ec20f49318a02005a3abc8270ead24be2f48424925b0b841e349118cb63f5a483c5e50839237e26c84538cb603342294759902e1d623afc75f104a1f4246ec1c704c90c96153832491b31d7c412877291af0104019805491a7196c7ea48cf8af215dc3114505826a1412466c0650105142e1ca816c8a0b141428548c98dae137a463c03701c607cc02d48c587fa142420f48bf8bd222de36985ca911b18e436348778cf60c9242cc3d50c4521260198068906b2d441978b48903b0c241e3480989d212a23e6c78710011f0628680168f53143421147a3901e1f023cdc2231c611de640787788ecb196c229473d890e137a39bc4870da613f426f47178c861b02370c06701121b2236ec065008201fa351c089092603fa333c65b0cae138a32ec3e307be16f632d865709b1151616d861f0a8916de40787648a171b4c26f44e18d461abc31144dd874a1fb21e1c3b307860baa226c2ab055200aa037c7f30f35007e00f8011080e01ba1d3c05500a60c340744133826204cc17543a58fe620221d1c4e107d613721bec3ed07ea136a1a8c5bd0b6e0fea191c0c908a10b1632b838b0f51093e32b86dc82a30d5433d86c081bf0a9c1a882c7058a0c8c01e81a1011200aa06bc66f0c9e1b9c2d886ce802f17a4211400f8042018c007801f1092207400b82b70156037c6f0401790920cb40b3802100ca005c06b86e302a2093c46788dd10b223641d187c7106e20d41be872d0e2e235c46f864f0cde1b3c2d585b110ed0df60b380170042018c1be424f81ae005c45f81670042018c127837d82fe37820a8c0d7002e22fc0b3865d074a054446780f3049e0df449643a581ae005c45f816711ba03cc127893506fb3eb439b415181ae1b8c424832d00420be41d387cd0f9e20cc3e5881f0f46197400b881d012222fc0b38627056605447d68737049e232446f82bb06a219bc46286950afa3d82127c02100c63784282806300ca36a40948e1882a3035c3718017103a22fc424832d02ce0084031806506ca0d8c15d823f0afa1a7434a84a10ce237846d4892f119a04a42828e1881af005c45f81671c42035c46980f302a23eb449689350dfa24c20a8c99d049e253c372895281af2074424800f003e195433382bf0c7a02ca00bc81d1092059c01080631bc21cf446382bf01ae0b8c1be801702a2388200bc37d02ce018c0108de101ae0e441c6873902ea005a1bec849103a059c03180211bc2))) (q (ReplayFast.packedGroup 6 0x32ca85ac4011ed142be01d90aea167120c18a90a100121e1a858c3f30b9d42be119806a841715bc10542c386060b0a0b5c0d302d542b621c8a00a15718643038448a1530fcc015494b801a252a853c041084d42960198f30a1471d0c10650a1862a044407d509f86020b0a84ec3bd06d1426e0f18187036114b60f7829e8a4f14b429386229f170c0c05480ea8b6f17bc1ff8420857b06d40d98189057a188a1eec05f0ada087418a83dd0f5e16dc3a180fb00123e2a84cc407047201b24a0c041074e3aa207bc483021603da0ddc11709d612040dd47879e6a1e1c07c8941040d425e20183f50b2212e284ac61d0c12112a849c3ff0a0217cc20e4bef88023f6a5f4cbe908e211ac5f74be997ca11dc5f450918bf615a2847c325020529861578a60a11b0044364508b86120f2a844c0c50ec9421e17082d101d91f763ee881aa10b270c23689bc804b00940db508381a626ba840c43b014141fe4dc83d7137d28f651583d7147941f6202806ca0f712bc32186bea0f3134c83bc3910dbd1eae202806a85fb193417e80b90f55118e2288462a0eb061c1f883f7006e01140155073815241ca061c0c3017e00aa823c6b5096921de79a874b081621da2eec5dd208d41ce32582c89bfb27c44f7846113ed2a266fe851f1c892a1e33790510d2e1f7c41c4a83951241cc5418477150d41ce23e847918352a2622f846508ce2a2280bc62d202d2a063d988288fef196432b85c488df00f4055446395021fdc237846308ba3012237cc0108de306a3fbc4750fee11a45fe40178822005a41bc479013912ee41b80f6896b12d41f184baa0e30e341324fa7880201a2104c217048e0a143cc87970f121d2c7d38208a0df032c0608052846300cc118506d8826107a835c6cd098d3e7e116806c8fdf120c7cf44ab8fd612aa3e1c7c30fdd41a63b487eea0cf04bc03f5065825e3aa2831c4071ed1418607082b701553e2e2b6820c8463101c11845a9836206d42ab8f8a8b4316841f285a8a0bf19d42668edaa0bb124c080505b899a3b6c30c8eac8cf300ac22681cd05d519de33b867907f541661bd86ce84170924105505787fa142421150558ce63fb2829c63109461a5a828c66f0d9d1c3e387838f0b7e09a2827c6eb07430dcc1d0504d8c0e182c266845105c2093a2ddc5bb0dbd412e1b883a086a30d4436d50498c0a184c22450478ae21692822c675049d410e2f783ff083920262408808a083121c20a83fa9f9f10cc7e7437d87da0df426c83910db540fe3c187a4a02b4054292478183b61e04290503d891a12ca3c0c7dd0f0140ee1fa84b2a073197c7d2839ea06f00e40355035891a040a7d0c4151f4140ce1ee90318f1e1292817c6550ac140b620b813500fd40467bc8481202101d608f8074833306140cc502b8e961e5a03bc2470e961e1c03b8007041140a618180e8a04f124c0a750258ae2172a09fc13f0d45407e324901ea0470c9434183fa8287050c03f43d98062147c1ec493d890624f2810c7e51279407e0d68f7ca03b093403c42098ada085c10447cf82061f3c07f501b83ea06da03bc40d00ed406634684f70959405e179865e827b04f43644fff810a3ffa1c5c38b0db540561c48102a0271f7c34a4231846201aa1e8c3d10af53e361288f8c9fd704942758feaa0231e3c1ee4f478e9a1b547a3500f8ea61fba1d3c3a700a524f621b893ca01b147c7a3500b819a11527a3c56b1e8d384e0f58e12a01310243d6494386060b1a130c3d71285097e12f826105d5401e21f8fce886310c43b24fad89d63eb2802c089020504f609e900387f6040c34183248347068c015500185a2052a7ffc121090a03da7fec56f04113fee20c807e9c4304f471048d98906047c07b88d902d53fe60708e5694fb29f43a64ff78e921dfc0ef4ff59e6601e27f9c12509de3fae7f5816b1fe31de43a74feb88163faa7f7c08501393fae09280749fd3100c35b844109711f3e1c487ce9fcb0c0c0764fdf89d212927edc03300d13f66203823100d93f5e3ac87629fab1ac443040b58c7e02d20cfc19f00553f4e055864b01591b7609a84170db9097620c825c9f9f15d42b986229f9b06c40da852d058d3f2e35885a49e5715bc0c28f2a9f931f643f840b5860a22a2057c0b5002202ba7e3c4950c45318635b86a51c3e31843114fc5870e1f3a7e1c4030d62167a7decf3700b13ede1ef83ed0b453ed603f804705d53ec621484509f5f15c42f085a29e7f00dc0208f3e9f5b12042534f3781c63cda7bcc4811ef11d7e3af8f9e9f4f001c0394229807608a47984f63805e3d8a7d0c6d309b13e7e042810f01ed3e7606380cb00553e4619287cf0c32181c22484b89f1b01ec79982089f131a342ec858e8ebf1d7c7924f81830a08227bcc4e7094d3dd634685d90b153dbe02e856d0fb13dae006807e9ec33d841044f658fca129a028ce5700a13d8e2c48f6d1e493d863c887e28a37062428d4f5f83f6037402c4f518c321d927a7c1fb05393cae12882089e530104739483f8f7a20fa792c43d07b12d4621c84a694fb12043ec498f89061eb2498c08501f514fe01b81ef00a1149604480fe84bb09747ae451b8a4a14fc28d48c99ebe1a5a45fc54103ad21de0948817106f001403a45b58ad609342da41f783ce07dc175482d854e263a041c419010520ae0608f6e8f83) (q (ReplayFast.packedGroup 6 0xb5c07451bb854a0aa40d851b9877617e28dbc25b05d546d643088a90c7a12e21dac3b5053910761fe841ca3030a948c051b38dca3e527c0c6cb12e21bc437b8a3e8333147c7c0877b03311b1e302860f0cae1b1a8d8c6050c22195429b855e8bf307c42fc829ea35f17ec754805b235b05d421251ab8a3e3b3a2c5c68d0b1546a629b8564988b311462182ea81a3034405145878ad6174c2c351a78a120ff425b51a58cae171a8d1c3eb07c610826bdc4811af5162e2e9858aa3330ee48cc51a1830603040bf519f8bfa467239cc6cb0e7146762868424a33704740bf5199844e0a7a8cbd1950c8215a28cac5690ace144c29b4073848a0474039519383a219e28c8c3e907c2108a00bc3fd0a0e005a4b5c68d12d5463e21b8e68a31b348c21e8d92a31700d41d3515f8576457a1d3c041214e0e9c754488387fa141c441518980823cf20c4c3d5031200aa142c5d90509461e2468104a30b21a4367518185fe0baa3afc4830ebd440e01d91809e0b440c78250698116110a253c4a720d21fba881c00d002204bc8814ee59da6084c77244a7890610f408784a6a3071d94271518184663cc28bfc65b0cae0e8a7dec2490ade06147b0480d9c263ef23ecc7d9101912a6349811109511f863f08520a2fb1c4c134517b92860b1c32284b4a2f3071c100517787020f222c6cf6d0b1945d634981709fdf10ec7f751638e660f328a7c0d322c529565108a550dbf0e1436f50b3822242ca341c683065140260848315229d1cd603090088b1715ac2c546c78d8e1cd28b9c7431f011df63be87d68573038415c4a078492281a8b8c3411f2945be15282a9036d45b615282a90c1a187c29781b6a2d707cc0f182ea88df030417542b9857211ba4a7c223129d3e062b6821b1f010f76241811107b93d16084850a8efb08841d2856d0efa3d128b4c223141d3d1610b8f448efb1d0c3be819904f23e028b3c48322cd05c60b887e709591fb63f683a51f11459e08584a68f9b08842b687cca2cb07ac2a085669ecb12042758115087a3d923e6c7cd22b1458e08981709ffb092410b8ffc8f9b1f347c05161874a16323ccc6d50f311d063da87409f5b04547d6515f811211ba7d6c43d1f59457624681009ffb3ff43e6900ca2b70aec07451598a3e08842c4515787060f1a0ddc11709d606ec3f3850aa2ab123480241a3835e068a8a9c2a5055206e20a1c047028545461f183f50b49425e20185a1212e169a646c437087632327fec1851ff9449e1ef9126a01312042b79008a29f121409080f8a29b010401a8f4aa2970aac1538102a29313ec8a3c487096d451619583871eb9450e044803d057602ca7e3c4971f8d45061f1913f87ea169a89ec417026a233289dc015005206c289cc3df07da169a89bc6491ef93ed60998fb4a26b196c06682eaa05f19648174e5d88123972899c4130b6d44c606080e88ebf00bc3af48d982162362041c0650105263e02f898ea0730a0c81c4ff584a23fd285dc215217516d62ea85b49f2b0bcc7ca47a988021ea2850c483214143b637c90eca0c300d48304f25805e3c923abc4070ead426e01b909aa1970de48655093881e424a7cfc4051f3d01b6200806ca0ab0de482a512f880a40da896c405215d44ae391814ca0e70c0c8395129818a234a28dc5770a350c8e32d83229ddb18ec776512787da1692892ca59144e1bf452d50c38806430a891c3b9053d3cf601b8f3ca24303040a74f59881e140c7ac511f891a12da142c39b0509447635e9112a23707d402c51198d1a40ca86fc03721bd436e02d85fb03f6436c21244ff890e13fc25951178eb21dda88ac43d07b14036110900ca227123425c4757847201aa04ec0050eea1d5c04e482d87fa13ec416511187fe17d4210510f81ba14fa886c43b07b1442e1fe8420a0e33aa483890a6a21322a4304863b220f15242b15105862222a2881c0ff07d601fa3bdc77b0f153d661ff8f589ef310dc7bc5101814a00aa87fc3fb10b30f4c42c49078822241a09ec48d0802018c2098fa70022005409e4fff820e3ffa7f7c1071fdd3ce62f58f38a1fb134c12750fb880a40f287cc40f0845107627d841ca1ef17ec21250e782ea014a12ec04104b93f161aa8fc48b9b0de43398319107e1b3a2e3c5cd07da171a7cad0e71f2a405a87ac40700d53dae7d384131ed5170e04480fc8b8317042e183faa1e719c434b4da98c5e19c42bf8694930326046d449438c9602a44a1489b87ee0fbc44d817309bd43c631490ef85f6197a420c3f907de01944208266a0730bd43168707207143b6313865ea1d706fc0ed50e98c660aca335c55d0cd5439e31682b0a1cb19147be50e38e4a0c2c43050e1843637aa86fc1ef036943767f19050a1b705e414f50d99c22392c10d8e00a1af19c47f650d5871e1b7a327c66f0c9d434e34b90d18fbe206a7fac40d1fea3caa867c38f20894336172826ca19719cc32750c9860219240d482c88cd318fc1828668a18f0c1431f8f7ca18b1ac412050c38d7a16923edc7d30fb541be1e9908890db21bc436802a915f0c2c38c88ae9e0b04bc782806900320f7c03f43a7871a014c02a906f074e03840e382eaa1830f8c20f50bf888a28aa85eced90cd6016285dc483062a42843b3820aa05701e481582848da3061436850b98d76188a85bc487081e13ec26f4cb3881e) (ReplayFast.packedGroup 6 0xffc1fe8401061e11148ef8533111228c2299d0db1c5d0c3e1b2841b0a0614341ff840101ba39cc01a805900320c3c2998e2f21b6222670a8e350bb238c2187c0b5061e1da4058417b87fa0374739803518f605ec02c8019015a0e34055906b0602395a0bdc3650a1a0374739803502f647ec00c888886d33aa402090e686bf0f5c4f6432b86be0da433d832a8a6729ec232853294f739cc021845501ba14cc23e8a84903f02d4055453381ba39cc545804308ce115460e4365884a0a3e602881f051e071c1b285e904c90d965fa80dd103e0a3c1f383e114f6071c79b83fd088a195432d845f180e184c30280db01c63e14026853307fe1afc6008be917fa098c8328ea9011e0cac0b981a706c92fa6196839722ee2fa2603c43b1911300621d8c8e97fb10ec645481f980214cc01b83fd17ea037422280db07c601540208bfd04ce17a485e8c1b071a207c22a8c06983701148fc4bfd8a6600dc00d8c0107fe0ff45fa80dd088a0a2c5fe90df03621924297861d2112301e22f8c0388d611642388c1a980314cc2fd91890bca099a299cbf501c60ffc1f183df23fa300429985f70bca301c4548c031d6246a2601c61d0c2e300a603c60b0c0e300e844920309b114ce6008bf501b603741ff83fd01de111429984371e2514ce90087650c1614cc60191ab1e35300e60384771805480e2df838f0db548061f183df09b2117c38a8ed898032fd41fe80dd088a10048ef8e2f0bee179486a8e2d1c6a38cc3668a3697fb17ec8cf8ed888bf2ff422f8477180147fe008801900a9006e00d801300a947f65fa80e3009a071c14791790bca47f41358c0587020e340bf4bfd97fa119460251fd87be2fde8f8826497eb01640e3828f17ea2fdc2ae85e504d61b74754813108aa2a0a5fbcbf517ee47fc16a84550dba47f28efc43b23bd47f68fe8058a3ff196c02c9179006e014c0218e570c421d928fec1c717ea0a3c1314bf780b22fdc2f4866b15052fde5fa8059051e23725fac381071a06025f9d12517ee2fcc8fe8bf497ef1bb437a86e717ed47f638386f123f92fd637686e517e947f637e8c2aa26b0e3489a4a7188fa29c28fdc05902f60a341839176a3f301041315179851e45e28fbc4071fb505ae277816a9fd704547f551e988262312799c49723d1083e799820ea2d315ac2ea9168926b103c49a51f580661d5a7bac217048e3dd43ccc79905091efe2ef842286931efc1a44519839e14642a34fbd84263ef28f9c72f0aae19928b8c30b0c761cc4454516b8dfa45c2847c2b1207e077215cd1270b9506de22280890572019c8358af91ece00dc72b908f01520364175916b030e06dc015864710b1423e22280891ece3f4c8af84430856423a835c60520d52be6310860d08852b9657c8af50dde2b926e6ce251b6e043c6e649119f02290a0f6c2e503d91cde2438fa112221cda8f8cf5d071a01fa80dcde91c7204546de43198ce60c622eec4030d621772657c40121f11e4620984228ed318f445440fb8ed21e4407d4c85870a0dfc3434c7b8c1a188415282ab088602ca45bc415116d316e15482a50a52406a3fec7fd0f492b5610b8c5a82bb0574124824d18f529ee15482ab009f013c026802a82bb32141238cae82ab29ec0ae815515a929ee53d815914c5461e15382ab230d066e0c2802d0335409e16c82dd054e0aac07e902722952b5e11587f183de1fc2563cad7066e2b1a8f7c0ed015547b6246914aa3d702b418180b29af735ec6bc51e981120c8408144ad822e12b28dccfb109713e461f584b88ecf00e43b345a383e214a42d14389880a3944246801101fe040c1c48f90a2f70c0c8bd4fff844e46e212ec40304b9131e0908fff090a131a4b5c483021625aa2c3c68d0b0d479e10d8e0ca3cb08b403641db85f6076a256c6930959145628a857aa3c7104c68251afa37608ac8b64589900216224c7c98f0fc93146062845483370abc0cd4767845a3cc207ac76701e9095e12b8033008201548528287214d050e20b814284af095c8d78e2e84af095c71741998062086c0cc4c4f98a2313c1754c5b98b6316417547f1806e46ea263c7610fe2131a8f0c6110319477e21b8dbaa3b30b0c02c518f9c4e04246f445738b4a16842b98534a15747648558810a29b10ec8c74f3f8182052a12ec6bd223d095e8538257082644447548f3f04ba45340fd85fb00b2476c06091c91b89477635a911ea1731aa485c51db8caa1964302861123513e163078f84a3b30fac1ef88110e2e12da8ebc43f011602b229fc403096503e607a80f900120f6c10642ada04e040a068c1ef129606cc29f82ad01a107b616980ea83c307b40f082eaa1230b9416980e88be30ffc2f8859f225642427dbc5f105363edc893852322563ac42b351d5811a11228e9c67903a20baa7d7c2d323a5168e2f885a10b463ebc14f829b0ae6438c7588560a3a70b4413640fb81f6002410651d183f617c41179122a39f142421251cd87ea12e2884c42523820ff42838f53221237128e1c7f72385317627d8c5c81ef047c07b506b8c26110a7dbc5f11f6d04a62068485025241aa8e5c6bd212d3fe601a80551ff201628e4c31101d1471e8dd829b053e0e041e0908aa38b02d4454863b036d470e1758259053a46de1c285ca84b309648db51c18cb219542b351bf823a11fc29251bd85d2)))) (q (q (ReplayFast.packedGroup 6 0xc0c8c081ed23260a6a304c18703690fbe17382e318d6313c0888c6487632b846e64347814a03a20f4c1e907ce0fbc0f0884510ba108403182970522214442a8339040a38120f4c1e112860c0c0f4829707623df430483471fca05e41e280b51f822a3c23b8aee868f0a6414b8e95129630747e08347151e1ca47cb8619211228a623884651451273e4e58339139d2bbe4f8833914252a3e4fb8339142d182618183b103d23df411485fb1c4d0ec60f4829703c2250c15286050c8a19243048a8f014e0b047988aef1d3a3ee42fa83b095df07a42fd8d84951f0a6414b83030586252c74a80ea8c1319240f48299052e0c0c30482c322f6252c0bc8e9501c9182632489430c7e191430481e905320a5c0f082c122aa264c84b84b502f21ccc84582df07623ae42f385490ac90ec64d983b1191528e61f291cc87632a3c1eb8eb283d307844a183030762191431f864914720b0c0f4915513262bbc7e04eb395522b2419d8ade95df12d40bc8eb90ad207ec0764347868e286419c89f8868f0d1c19e89e883d307a421242939d3a03b20f4c3b10c92250c51c82c3014e18fc30281e1054a2bbc2b4829303d23cc47dc907e95df28e416190b5147205e41d8864912860b0c05281e1060603b412b90ff0b862bba74ec1f71ff128e61d886490c7e250c1608e9d147208a42128179203641fa74ec94303c20c0c51c917b045205e4072825703de47fc87f86c915df3ae483f43b1876205e421243b186060ec40764a3983e215a42b381ad220117765218a39098a27521d8c303058e2bbc0f091551efa250c11483b11d723a7418182c715de3df44a183b10bba07bc75983031efa07bc16380a5014e14bc3088189053607448e343b186063c440f783b10ace440686f829a9e2322a4871873109690ec60f791c1054a06b47fc8569076222a22eec30315de17740764eb9a31e37522eec3031efa08ac12b81ef05363a541c081d1211617741364eb392963a52577d10115dd3a86294856895df07848458303058e3df41148fb915de0b7c17180a71286471c74ec1ad20fd2b965728e9d0dfe1b9c5754e9d95f61c145744e8d9d1a3acc74e810b1e213a367508e8d02223ae2577c30315de3df2880c3031efa44040f780eca20344048e08cc4a2030c0c15283b1058e3fe47f24ea1822e04247504fcf8b4a45447e750ff870642f2876c3a3151a3c1a219c4330d0e188a873c657070a460286fc3810cb2074c8c050bd855a051a7dcc383075e170c4c04aef83de3f92571cdd7021237aa570cae11b5e04446dd4ae1821a3ee2548c2c70c16023a156c2ad01f92a3e5778acd06762ab229cc1cf0a710786181837f03c242f47be453983aa408a24bc4a3094228aa0f0c37f064a125c303860f06060b1c15283c703c23fe4076449782e6437c1bf84970a4a14e224bc3eb07e2125a546ca8d151e2b842628aea951f130c2608ae2951b2a3c54684bf1521115e05280a71286408c436886720de115c43550df86060dfc16390bd8c0e0c92832d057137a12744dc5057938a28d424f8a40a07738641118e40a06f2aac559849d1551068e0d1913683db0c0c15282eb03ee07b40e481c52047029c8804fb183923ec2809c67106f241442e68839042e404a18cc6730f663f8c18c824920b1407601d8fa6813b04947f9809d02d5125e1f18496a02b104c82b5003824a28c2180c1a506013f064e1847113713ec60e2802a8c5318a432f492f8a0224ba7adc67d0db1106603284191eb53e961f2903a88ab01fc02384549f1b15bc7c646a58d4a3c3a7c2c5fd08413dee28b818c899f133c8054f618bfa1a9279cc6070c2e14da58ecb35163a16c459b4eb18e62143a754c61d0c12110a739c0c11beb134c0a54caf8ce61b3a2aac5551e052e162d58eb090d321a480b483d902620f235bc1c103bd1a962808cae892f14e41928089092e2ff22c8c2df05a207fa07dc0fb101505062498525200a05048579022891f1a942c886b721fd108e2078503026a050c4668423170a123c3b24df384363caa659c6431e81323e2008cb28f7f0ffc3df442d885a10ac0814b89880e08e481b448f8c32123c90184de970b136c1d1849124052e0e338869515032a047f643018602439234ec1c722691a6634c86010d392c5e1c18177029d2c563168fc1202d245e1cf8fa5202d24167bd8df291db241448b88e304ea23b248bc27f04e2245a482c90511c209e447a4b1396262e0c58a84c517112c4e5c28b13097e2c5a5c2c4c109862e12645cf0b1bea086c7024c5b85a60b9407647bf88221efa2dac40d0b691b4610986d0983b0c2c8f94c1b88023ce2603c08920290c661bc8318980b00dc62d493587fa24d220ec40f083930060068e508a670bec8764431819a14ca064c0c9086120b6243882c97fb019c8014bf580c23d8215ed16f05792fb633e83fa961b098c5864beb811240540db4be9881e10823d6c40b00ba1eb25f3c5011e0d2a2e1cd8f0e950b0fb42cf4a7b88222312518c40d2039254e4a9874e9113139420f4533899e3ec21b2c5f723390c3e187836517da1c0460c43658dce1bd45f5430f98222f9c3758c1282f70d9420d85030a1a0ffc1fe8401061e05ec27291df1c5e38d47168e2b1c6236e43468481094a1fa43e9910d1e4a37dc28e8037118e07d400d91c50ad10c3e1b2841b0a1a) (q (ReplayFast.packedGroup 6 0x19c41d9882f105220cc7d187b30eda15fc1638649063616042368b0721e22caa2c0c1e90606004c16f83c702e6276218dc377063515fe0a98091023603cc2ee89d4893b0c0c0f4801305be0f1c0bc8a4113a60cea1e1ce9701fa040470b801107c601a219dc943146a0c0c0f4801305be0f1c0bc8943096a28ac111830303d2004c16f83c90dc60f1c0b981e11286128419d8b25179e0ddc079833d0ce23fb474d87bd0b8620cc163862507650cee11184a1060607a400982df07921b8c1e3817303c2250c313833b0dc6128431390ef10361f7c50883b3867a43ca19dcb05169a0ddc079833d0ce22a048794223867607a4009830305be0f1c0bc8943044626f219dc30303d2004c16f83c9078e1cbc8ce431d917621c4015407d87d242c2009c30300fa1914009872511510c6642290f8858316c482c401383d201f418c82c10026250c4de846d13710c660bc872b07990b0600989c2847b1b0c42e8ae684471cf44dc407d8026167c03e4127897a314454641238ce20a8c32681bf05f643bc40c87b31fc61d2432790510246049c7448249063901f6160801300fa439c0f481e10446147418c894b06760ecc0bc823d079a168437183c315a62acc57b82050b023b721e1c3c30b0a38721e1cab5155e16c406b857f107a176a1d9c9431d66252c25a83c30766127470b43b395a62acc1028e028677078403e8013058207a487382230632252c4a18eb30766085413a833b047a12d41e18e09093a271219dcaf706762b3a1d9c01313650c6628e89431dd60ecc4e78ab315522ad45538aa5156219c43728f0f063220a47978da9128d273e51d85a113ba273a51dceeb101f203c78549dd8bda389a4e7cf0f138a271c37289c287673bac28e83030c7e26cc4078f0b0b421cbc45442238582004c03e90e703d207841118eeb076618fc86389dd035230744e78aa5152609e455749dd959a2af4556820504ea09c47708aed0aba2a621d9ceeb12860c0c4df913703520ecc4e7c80f1e1614a471343b395662aa455a8aa7154a2ac454986310dca0c6440c90ee8447004c11181e112863acc4ee817907660f0c05a846d139d27760f0894300263acc0f483cd13ba1cc423583c293bb250c0f080131d6611c44e7cad115f60cec5584947928e2aaa4a5cab9157e0cec552489b8c5618c457d41dd85f606fc0ee42c1802607a44a182c1079a05e44dc80b521091cf623689c28d871bec3748afc8583004c16080a71e62167e181901f128641fa1e1cacb12962ba2160c303054a088c17183c301d108f60bc916283470494104401384460e0c0f08303034605e400985c301d1004e0d181e902f20f34395873300fa439c4a1830315221cf4031823d07e60f94160806b001a004c57542c19286068c0f48179079a1cac11e8a3907ca0c0c873807d0e661cf43618f69058508f6181894303d2439c03e81a302f20f34399872b0e7a088c11e82c1203e167c4e7889a8b3f101c2cf423d8606250c0f490e700fa068c0bc83cd0e661cac39e823d05833dcc16082c2847b0c0c4a181e921ce01f40d18179079a1ccc395873d0446273c11e86c38606407c0f481a302f20f343998731034a1b0a11ec57d0479273e2028fdb210d1cf64c08a390c16172c4e78fc3203e100c2d2460b87be3e420d1c223070601f487381e903c2250c0d183cd0c16170c39e8981096a3e9440886b10e52172c4e7c241139e28ec4ee8dc90212377a4eec21d147a37644ee8dca947b08740848de113ba37b251dceeb101e381471489dd8baa09245b649cf95c63c2a44dc89b1e16045c0888e8e91373c2c75d81091d450b060538f3083130b0405280a7054a408c0c483f107e641bc219473d83460c0c5f780ec8d8715a4746460ba052068e111838321ce07844a1830303460b1c7d9917b0c16125c36180fd0202417400883e300d23ab42608e368d8745ec161901d0761125e24b905687df3bac0888dca834707840f490e700fa088c1c183b307de02d406e85c312861b0c89e889b0746068c39e89cf13ba3d447c749dd946a274e2368a56939f273c19e8a1108da285a4e7c4a11e1e3a6c37d80f3142d068e1d1906f014a250c181804b034628f2422c3df07c6137a361c5c30d8642d429f46c389823ab430586190d8621145098a2b13aa290407984a3067a3a6a422c73d098629642368a368e7b27442eec46d13b113062ee84c113ba12fc4e9453f96923c1a1f7c94310221cf425a8645132602d41f788450a7e090436089cf0c322bbc75684c1207637f2260c4c1098628ea422c943102243021f7cf0f1e0e13b44a184b5108a18641f748458c8a250c360853f09120fbe75685dc84470c0c0f483c72302181416380dd03c205cc2e181790792439c4a183ef0446037461e42238c0a0b1c618917f02222114620865b132612d43588c7318c609041118b12908b31b44c98cce87df45fc32a865b108901f687381e903c2250c181838121be45dc1e3918102f205cc32d86050caa45fc16385c3189e098c132807d18ca211485a83ee98cb12d47d287290b89313e18181e907020f1c0b982631ff60992575c303204600ac161803701c92b860b9838302952b261c081d1230121164228a8d21da2b2464a4a91860602945484ac9862a32a2547c17321fd252e19d8aaa90bb1b94575484595922b442368aca83db) (ReplayFast.packedGroup 6 0x169e32485368b3f2e2429b4581897a15fc589445788ae37e22bfc385049d13061c08ac90cf1111e1ea83e11f9e14da15cc3850e320f3a0f1c571057104462608dd11b76041c6f3410182023e2c0078357020241cc054864b02220c0c15281e301d20eac79b8613088d078e01b81e28abf1d2c3aa43f98ada3dd21afc3e307be0e0c1c284e282030d7c053800f06ae3cc41fc82bb02020d642af857f0b0205e416145819bd6147c6ee457f8606003c1a6835702020d7c15d80a707f23cc42af857f054a02940e2907f0216375c28f8dc68aff31cc28f8c568abf0fe427fc43714590fe61af80a7001e0294088810106ae0d3418182a509fe3cc463583f91bce07146e8848901da0e9c5478dad023e2c842388b2e838b170c8028a8f1c420fac1f881c487f3029c1ab8f31057605e41dc83bd1c2e02d41fc82c889ff0d7c053800f0576044408083571e6238ec28f8df886bf0c0c1af80e8898313047c98db0898304540858dae86bf003c1ac817905860d7a24fc10f1b950f0e482822107850d7e00783b9098204441af84ff2206127a27fce17042e38221afc00f06ae0d7a260c1110202003c1ab902902f20d7c1dc835909fe440c16184c089ff0b0c71d44c19dca3bfa24fc49f1dae086c763449f8442085c761449d840a3b5a24bc3eb21810d7e1af89f289170cec5558ab3156a1ba479044898c7e19540078303054a19a445483bd075a03a4076918103d63fe2236c3790b5a2a1a22bce3b0436382219dd03708ae0cec5c34457894612845bb43f99c7608846fc43c3842e37c219dc49f16fd0b264f889f708da27b20b3c167108223b20f2c00f057e02940538357069a0d64152865921be46040e781e5057a1a1c42c853911da059a15ec3f9215107961fb83f1005504460078303054a07940bc82c70222115c15f8f11057a1ccc1d685691e5a157a15ec30303ca05e4163833b08ae003c15f8f1105760f0c243848b1db61224756835705920d6408082bd092e127486c86e5148e0f5c519449d94960f5c51b4497946a0f5c524445783ca10ce0bc90288247279c4fc89e913ee272c4fd89df0c4e1b9409141f7870607dc0a343efa1c237721e1c00f06b207940bc82c707fa12e21a3c00f057e0294053834d06b20c0c152818b18a210ca0f0c1e113ce0dd44f4411183ca05e418183470221088e1c18b1703ef095c1e7411183ca003c1ac811109f60ff4756842f237107864f389f513f227dc4fd85b10c4e1b9c5434111998a07940bc8111070a0cec181871f079e0a940fb830303c1044600781e502f20c0c1118110859300cc3d54223857e03a2088c00f06b207940bc82c7067628e41ab834d06060a941118111059244bc71742bd945227da0c5c3d5054a460472b818b0055067e1f383c28223185c1ea861d006e0af40cf811107870fdc25c433b83ca0ce60bc8fe48447387c21941e5801e0d6425a8f8b001e0d6425a907306ae00dc0f281e383c618220f2c00f06b20d3415290e703ca05cc1d58f37077a45740f4d17f03d107960078359058e12d20cfc3e107ce044601b804d033d04060078357069a0d64152811121ce088c08081e5058e472a0c6c2bb031a408a0f2c2a50606003c1ac834d06ae04448738223020245042d080e917120aec80285f50bde080476781e5030f061c6ea42c7860602a40744187858e38e2080d14102f205cc1d58f37077a04040c381e884470444873800f06b20d5c8a0834d1fca05e40b983ab077a04040c3918103d3195432d84c1192a336411181e88223003c1ab83590b4217d408842c7821637a20e2c04903890b0e24b90648447088c16180f3137a1bec4e242c394321bec509422393aa1bec4ed41e99386285c07989d883cb26c44df81931365074670b8df904263822088c00f06b20d5c2d0830305be04440e841e1854a3fe407441c585be0b9c0e241d1a2720ffc20f41c987c20fcc2d341c580ca19e47ae4187a272211489f84de822305e439983ce80270f9c1f08fb0801f07a4181801305be0f1c0bc800f02220b0c0f180ea8223250c0e281c9014e02940888187005621b443d846d10c9061e01184568223431c0f28668801f0c0c0f4801305be0f1c0b98179079207844a18223001e43947d98713014e02942e181871dd607441638e9902223bf44c98e1883a3170c4228f6909fe0fbc70b418785be0f1c0b9818707921ca4392871302f20744163833907461d94217840f09bd0ce624e85c318a23c1c19c90b50a7e43146fe42c7897a314426041d185be0b9c0e8884110da19e4433818988da21f2007c223060607a400982df078e05cc0bc83c903c2250c25a833b0c7e431c457872f058e170c1e1800f0312125c2bf4189830e0b7c17381d1108206222bfc49d067a3a6c07989cd139209e44eb449d93c2285413c89fc801f0c0c0f4801305be0f1c0c38179128612d417381e11dd6003c19e8189159207542e38497143628544fe85b11e010f0e18181e900260b7c1e381e102e605e44a184b50446286424e90570785127618181e900260b7c19d863f058e431c0c383c90e5e12744f243c3878603cc4ed449d814a029c00982e7110221fc529802b04f22b24505433b867612740f08a17060607a400982df078e05e40f0846d1425127619d830303d2004c16f83c702f2088c1e486e302e612742518631067a))) (q (q (ReplayFast.packedGroup 6 0x2ec20ffc6710d2a2e0c41783791f46305c2998b6083cb042c0878de11d5e2e2473241df84fe09d45ae8b61169a2cfc31390df202616b45ac418d96722e045be8b6f0a660bec337862706f22064410881b1fc61e0c3ef86cf03be175434a416782f20c0c0768303001e0eb41528f2d03c2094c00984a302f20b1c517800f06ae429408090c9014a029c18183ad054a0784129801301e2126438f86e302f20b1c244834d065a059c70981c5030d059e85284a30cb6059c51b818b179611945e7418b86f216b482a883f20a1059e0858c528027003c1d683bb02f20b1c08083590606004c4b2896702ce2d7c0d490c9014e02947d8918103fe1844026818c82cf003c196835902f20b1c371825300260d345e8871f183218243bf8489182a0d5c5bf80f1075a09fc17d81df037a07048c086591819004e0078359069a004c244847117bd004e078871f0e66003c1d683bb02f212241ac8013185a059c8c0865b08b6307a0b3c30301d20b9c00783591342268c1ab8b950606029c05285391f6213046128b690b8e2f042d7827f040a3b7a009c0f104a6078438f8733001e0eb4371817902020d5c19683790ce60c5c40c83470d9e20e43da90550216043c0f2818b2302059c86481c7014e02942e3801300d637b20c5c6490c22321c62982bb0b3d059e007835906ae1ccc38f83ad0776059c0bc830305ce03a4076800f05760294053871f0e660eb40bc82c7020219241ab835906060a940c584470b3e13042e38dec83cb1c7c399800f075a0eec0bc8303054a196479681e4868f122400783590b6216b41a3873d177e437c6114347801e0d641818a4f054a437c7968b42862f1ecc7f1875481e3094c0f0871f0e661b8c0bc82c70912003c1a68359065a0d1c18b88190f663f8c07884a318561d545ed40f198262f34339905521960c6c07884bd15c22c8a1a3cc270946303a18bc25303c21c7c399800f075a1b8c0bc82c706ae0d341ac832d06060a9418b834706f6128c5ad81c72302196c2328bfe86f71ccc2388c10868f0dec2518b9116c62ef46158bdb1e5a08141a38c2086f72dec5ad8baf18262f34796820518120d1e2d985cc862f003c1ac8179058e1ccc24e862b0c4e3042129c48902f20b1c7e041e18e661b8c244800f069a0d6419681e10cd2094c18b8acf15a62b4454a85830bba14ca18bc2530cd21ccc3718179058e12240078359065a0c5c57a8adb15ee2a7431586c2862f19a438f8733001e0eb41dd817906060dec12986690e3e1b8c0bc82c70912003c1ac832d062e2a7c54d8a9715462a84315846c862f094c38f86e302f20b1c244800f06b20cb418b889b15ba1c6456f4317862e43bc40c881b1fc61f7c8798af315fe16b41bc8cae862f2bc457d846d15f9094e0f0800f07761b8c1ab832d0c9e1a641298631062e19c4879882f10523e8c3d98fe306360d1c38f87330dc61224007832d093a2ccc31f8c28893b1b8c877434784fe160c21980a705760d1c77f90f503a10c5e34c82530c9e19a40f0871f0e66003c1d683bb0dc605e4244834d065a0c0c18b837b8cb207968c081d503ca03a218bc631062e2f845ee90ef0b06177218bc6310cde414c41788311f46204c8778bd517b216b413f85830bb5094e34c864f03c21c7c399800f0dc612241a6835904a62f6c5ef8be304fe0bec39e881910421e4c3c18813062e2e9486f86b717ad0c5e13f85b1037e0dec12a85db0436076a129c6990c9e078438f8733001e0eb4371817909120d64196849d0f663f8c3c98755185a30ac39e827f10421e0c3b68bc1040a06fc1ba8253062e01c407880f3028e2cda3b6c489001e0d6438f8c2d0e6630ac0f0827f13460d5c1d683bb0cd2059c080830321be30940e081db031e1d7405380a5068e32dc2604755801e0d6419683790ce60c6c82a90cb0d9e03c425e8ae1163a2cd486f85ad1661127634c864f03c21ccc00786e302f212241ac830310321cf4613827f01d21224007835913360d5c399871f075a0eec334816703c20c0c05380a5068e32dc260849d177d1cf631590ee8d33193c0f0871f0e66003c1d683bb0dc605e41638489069a0d6419683030d3230445e88c19182a09fc17d86090efe03a41a38cb703be06f48c046098ce61ecc7f1831b20aa432c3048b268d33193c38f87330dc605e41638489001e0d341968699179e2f345e986270a6619bc86946998c9e078438f87330dc605e41638489001e0cb43388719181e305c2c1869910521ecc7f1831b20aa432c3048b248e33003c371832d0c4e1b0e879882f1f4643ba327c6690e3e1ccc3718179058e1224007834d06b20cb43278b5d16c22d6c5a68b5f06f2189c54385ad0b622d6486f8b3e8cd3078400783bb02020d5c18181a92192029c05283470cd207fc009806b03a119a685281d08c9f003c1968359069a1224334864f08e22d3a334c47116c9193e38f86e30c6219c487988290f663f8c18d847116ce2c2c31fd0552196182607884bd15c11776868869883c305e418181e101d10d1e00782bb0e3e1ccc1d68179058e0404324835706b20c0c51c84fd01da430c1a386110a6d0d1e0078359033e28e405280a70202192418182a50316387c1a341e1801e0294053871f0e6605e4163848906ae0d341ac832d060621440f0885313ee27b4260845b0cb627ba223d06f088d) (ReplayFast.packedGroup 6 0xb6430d86db04d633240788cc70a3e3272078ca45140a16cc52540ed8aa61512075c03722dd035e15382a5106a0a9c152833306822d12053c5e519850296378887c809f00dc8b6404d85b60b6416782dd1889003e0268303001e03b2009ca3f14821b94521400f8202003c1ab83030026440c79880a70eb9004e00783b9009e0134009848906ae0d641818f8b01d60aec052404f809a004c00783591f1612d2026c00f0202004c02683bd01ba0c0c3ae81af21920eac0b9834d06b20a9402a91ff008a395c07e90e703d10136007830322b641cc009800f009a411c02783bb09120d5c1ac80a585860744164404f801e0d5c852404d801e0c0c8ad81010c92035c29a800f069a0d5c0808303009e039406b875d031602940539073009a004c1ac82a50c22187430b85130a2e07140fb8123070a0ea484483a3096a03c40c34123854a460472b81d681af0a94181800f069a04043ae80a5009e029c1ac83570912004c026907301ca035c1e782e3038a0e0c1b58fe7096a049c422806b024603c44d9412386b20d5c1a681670245049e1528303001e0d34080875d014a013c053835906ae004c83980d7079e0b8c0e283831fce12d40938f3118a2059c19d8b131c6d059e1ac84b50bde059a0c3c4b50676160471b4127a0e6049a09fc68710b1049e25a8f31024e122c078c2c303a1035e1d4825701e22a3c156865703d1013e18181010eba02940539073009a004c2448649001e0d5c1a68359054a013c1d480d70ace47048c084471cae073c01582bd07ce16940cf40d7801e0d3418181010eba02941ac83570c921224009804d20e6013c12b8a8f07521d7415280d705ce3a7206bc64906ae0d341ac90e72302196c8bf818d151a3352027c4b5079e0e0c1c283810b86013c0c5818715ca0b0c791404f85be0b8c2b385130a6e078c6e2404d82020c0c0d4813f084a004e0808649001e0d5c1ac8303054a05e4163801301ae06a486480a7014a04fc0ea804f067201340f081e507ce079c1f0802b079e145c7a6853083cf0b8c2238f7b0055079625c8be90a1d078616f81e7079d013e0ea810101ae432405280a70352192400783f707e23ec429b86110a2e460402783a90b2107561ff800f06b20d5c0bc83030202004c06b81a9027e449c210413f853215641e782df0401035e00781d50866035c5c482bb0202192409f85ef0a6904fe2918e2e81af05e418180e9027e05e4009825301ae003c1ab834d014e0aec798850f02ce077e2499004827f0c0c0bc8013027e0b1c0808649001e0d341ac82a508660aec8aa80ed0c1605e40fb81df090e12e433385371ff218743b2835e83bf314451441d582f20c0c074800f0576040432481df0a2614dc0808303002605e4007835906ae07541e7838103be144c1c282df03d9063630891c10b3e063429841d5801e0a9418181790752075432d80f083ab003c15d80a502f20b1c24481010c920d5c1ac82a5033e0ffc7e791c10ae5067e8ca80ee82cf115c7d483ef0216371c10d8dd6827f04fc24489e2827f0404324800f03ca144c09f854b08660aec29a413f83ca059c12980d702f20b1c181813f230203a40ea81cf0202144c2448649001e0d5c1ac80a7014a0aec15e859f03c214e41f3819f133225842d284a308ad07861f085a50a6d04fe0f2813f01ae05e424481e1001e0ea41c282df0202144c1ab8359060603a407682bb214a24140f6c1e30a91079609f825301ae004c0bc82c709120404007834d06b20cb421982bb03c228cc5048a4d14ae285c31881bf094619c41ba82051eee1ee43de87951066095434d85ab0b6615f452c83851e721b6a0f0c2711411077e12980d702f20b1c2448101001e0d5c1a683590606159c07482bb1d9e062c0c691e71c8906368a89005030e28e4861418b971203ba0b3c303002605e417183cf0cae184432c813f01ae12240808649001e0d5c1a6829b02ce28245268a1714b216cc1028cb082cf17842f3852e827f1224007835914ae062c00980d7001e059c09f858319c6426463b418b8606004c0bc80e5091229420b3c4890dce04fc32b8a58827f0c0c009817907020f3c07282c709120404324800f06ae0d641529029014e029415d844710f607b2078c29301d1035e007835701ae26ca072c38105220f3a06bc179058e1224007835706b2035c5c9847116fd035e244800f06ae27dc238801302f20b1c244800f06ae0d34196830316722df45b782fb0ce2035c5c086e501ca1264078831b20aa2c44085810f070637bc7358767079d03c63da8839219612f428740d782f20b1c007834d06ae2dbc151848916fa1934009832d0606439c82d80d7037a2dd45888377063602f43a040e582f20b1c007834d06ae2dbc338848916fa189c009832d06060ecc41487b3063603a40768b11014a088c0fb813f151d035e1c2817909a6088c1278ae11e660392009c179058e12240078357069a1b8c1dd87330e3e078412980f10026128c0b380d70cb2062c59c8b8116fa2dbc5bc853306f216b486e88188317128c1ab834d06b20cb42c181df192e32f40f2811522a232448028c8881af059c0f082530026128c078871f001e0eb41dd86e302f20b1c2448357069a0cb48c081bd031a160c0ef81e501ae2d345e7853305f63e6a06bc1ff0c4e305c0c5905518161ed486f883901ae)) (q (ReplayFast.packedGroup 6 0x1bd438089a28917265c3758994891312244a886f9129912263838701133511ee43e86f91101115e22b8e3488df0f4c43e847b08c2210c844886a8397072c2a4446d90ea16b4442445797de362a223c3e1002a01a2219c85b065e217a129c3f307c208bc129442b8c961122210c1850ade2fd21fbc3e107d2107a0c4c18910d90fbe1f083e908410f9e021876487870b547ee43b9958e0cbc1a08ad287673fc428543ad815e41a4055437587fe17cc286879086bf0dd41af8117022636ea148c30d05210e8e24f8e16812f025c19d437b860e0a647f343798dca19bc829437586be36c408c8de686d7246c37e891886bf378c1638e2486a310ac22140c586120e040cc82eb018a138a158c383070223320c8c63303220ac481f835086af1cbc7f0430186ba0c020cbc1971f290d4613890ea8237435c08d876b0f750d1e5f68350825703cc095433b85e243a219cc4a31cc50cde04c809511250c5e31a8195211d0c0e17f835707910b7e4269156859317140e985ca858f045408b8db6857b14642a383d500550ace21f8441119d0ab685381c720e10aa610890a5052b0f0c70788151bfd0a4e35982bb046a4272148c1c703310a3e11a85a081db03b4212428b8bde109213ac2d505a2053a12ac0990565094e11185a484670bcc58a422d8d3e1aac42c42238d4e1ae442c421b89021a347ef420b8cee1c5a0edc1bf04f2076a102c1c30b661fd2095c3771fda04ac3b887ba84070e0c0a741ff8902102481941f78826394480a907d001a0a2c7ae41ed892603fa0f4c6710635079e1f78dde83cb21dc3f241e387ea3fa480341e1a3e2052a0eec5ed1f95075e2408f890d1a13a4818880683ab10047a940c3818603a20e8c56d043a283a0e7c3ff1ea9071611585a2836726c44e08283136d06be01d806882e705cc89841a985f2055c825419f861619920b2c165094223248274199871a11ba0c6c63306820ac20c5c63d2209061e38983590791059e1ac87250791057610a820a824f049c02280431019049e029805503d63cda090c4af0885040604288d881fb013c61f40f18ad610343f1404f81e203f40278cb504ae04040ec8c831d9e31bc6558251033208c466d4101996a0b6407885ab05b6095c136804b05360a7407e82cf084a01640bc8101079608b46374101809610940bc860d059e188416e82a50556141c22180e9006a02ca07ec04f196a03c42d5804b05b60b6430a81fb020210948888f5701fa3712027ccb501e216ac12b804b05b60b6430a81ef009e3714136842501fb0a7439880fc8203187c3068537196a03c42d5804b0c3e0b6c0fd910681e332d46338c1b1991013e65a8ad703de013a075c0eb024a048463f918718f103ae6408ccd023e461c64940a78da62232026c17700fd012e02680a701d632ec65c804b0422040464d8ca5043a317c775803b01e215648dd4101814e01340758cbb0096086c65240eb809a03ac053c04b0202029c10985ef1955029e08080a70bde3b3a080c0a700960404110821719310406053804b0202328a053c0a7046e17bc63740a7824e029c025821105b60b6416782a905ba0a940b3855902ba06e20b3c04b04220b6c16c82cf05520b7415281b102bb00ec56a8c70814f0134025821105b60b3c10180a6824f012c1088037237607d40258211214a31ba080c2131959013602585f5009a0404638821b18b10406026804b042231543f8815c814f187c30682a50a5e06ca026c5fb04523b3c02685fb0096086c655404d8bf617d466d404b809617ec02580a704ae0132053c1010096029c30f861b0c1a0b6416781670bf617d42fe85450db6199409387f10a62336c67091ab17162e3c5c685b30de22dac1488b72824f012c2fd85f519b6012c2fd8101024e320c1288caa824f012c14a82970516059c05385fb05b2186c2fe86db0bea049c30f860d0a6246ac167860d0cca2e9c5da8bb70de233820b3c04b02bb17ec0264127806e46ba080c04b0bf6029c66e40ed8826429c147841e8097029c02582d905b609948538c3e8097012c65a40eb8bde32e2025c04b05b6029c30f854880970b6c16c82cf05ba012c07585f7188903ae053815d00960b6c16c80a704d6312462185ef188e03ac6178c3722063ff461940eb988e312c30d860d05b20b3c61d83c90d8203b2025c04b01d6330a07ec60d059e22a2075c0a7199217bc64e8ca71ffa331a06bc23f13cd012e02580a7006e03ac8dd859701fa45b40c782db05b209ac30d860d059e0a9c15285f70aae0f2436080d702022cf45cc8ba117522eac1778633024d040615382a502020bd40b38b9f174a2efc5dd832f0c5a048a0b3c2f5054e0a940b38bb917462e740e083330c66423a0b3c2a7054a1bf48b58f0f06662e5a080cb3b168245ac5a140d7820209dc06b8cc1049a31f2080c2d90c361b6c15382a502022fe45e28bfb17922fc45ab82fb0c4e049e19b81238382423a080c101144a06fc15382a502462f0c5e382ef0c660cdc84741238c4e07743728785104643ba080c2a7054a2d1c5a58b5316aa0cdc8d940fd809603ac01b91bb0b2e14741198c4d194e029c2e88c7518e215bc03b85888097012c66140f1807608cc8a940ed872e1a3c5d5404b814e03b42ac85f70bde03c40fa82db05b209ac16e82ab009632d40ae885710aa069c4f340f185b6) (ReplayFast.packedGroup 6 0xa8c338833d06ee0c6c09587b7097a0bf436f85bb0b7e21d4150c1c310ad048e1c28faa8177048c05d84c108ad098617f837f069a0f2a125c3f307e20b8c1bf813e831b0f4c3fc412d802a00740c640bb825a259c09180bb1335063602a8d84825b048c238899a8247115c0c6812d0496035413082a122e2048a150c457025a092c06a86e7031a45c4215426192ce1b9c4af424b84961b9c374897884972654379897e825b02a40968987031a0c2c1eb876912cd04b6054824b01aa256c096906f0b2104b605480d50259092e22b86e9031a0c2c1eb824b0ed22562125c18d06161b2c014801501aa02d448f824b02f23b64072866b238a154403e890f11d225742d981951da1092e06a830b123e07a60148015003a19ac8e288e900ae06546a8418d8132115c4a886e701aa252449d80a904c1026622b80990d961bac291848b01aa02a44b3812387ae261a05dc47d0246229204cc0bb0132266c23e8465114a41bc4ba4123a25211944ba40bb8132268c22b83d507a6048c776863b0a9a02a44788f7f131a168c4ca82f50506070449b8651099a4414151836d12ea229405d8ff6824702644c380d507ae259a06ac01507a6009c299409988ae1c0c04c88b901aa026428b824b0246063408d84cd2406181c88281e91132119c4aa41e987ae227c22e896c831b048c22b87010855048e22b87010c764414054848b12be2284266854a823726241eb8968815302a409140d58132145c08d866b0132145c125811b01aa08440918343031a15440f4891311d60bd40c880b5124907a6317858507ae07a2125c3d30c7a154c22141e9921e23a44ae827305ea06fc0c985110f01063628b8015003a3b6402b8d84825b256c239889e82473bb42ab84b48237115c38088bc81ab026428b8029002a0f4c00e80270aa622b4054831d07ae162445940bd9dda02de43383d710e502a62cb852e8133115c37e8393002a009c1a280990122035424485130a4614d405480ab11463f4c056832702c224cc1b680bd11b60e4426985bb016d02f61e980f30236126422140a988ae035428985230a6a0e4c2448091068a1bf409188db02ae07a41b880a9225224a40c6897305420bb487489330ca602f43cf87a10d020b143a4876f0f92480c25e812d073a092c1b541e982ae02441a28015004e02cc4b18327094624cc1b680f30235035600a802701aa062c05a80b281ab0054013881e816f127c05b865108ae144c29185350726122404883450dfa0f541e9849908823dfc49982a306da063405488a305ee058408d80f311b6146421885bf12e60dac05d81c3059a1d1406a418d81220d1400a8027125202ac17690e90f3e1ecc0f488db02470e440ba8e72816f194422b85230a260e4c24486fd07a6110c7b3864b209a480c494897306d60a8417690e906de070c3cf8749017a236c1c890fc8133115c37e83f107c202641c5844b08ae1bf422280b7031a24a205bc4570a26148c29a839309120d1437e83d507a60a8417690e90f3e1694285912912e6112432986070c8e480c4c2836b06de048c2508eef061a127c05b81c30e9116961a282ed21d21e9c3a284570dfa144c29183d302c21124826897301760352225c4b90896258a1c5c099071602d42d28445068a115c38085a90aa215742ab85af0d1a1a2c251891f12ba23a44ad82ed21d214440ca87e10f4916be1f0801500d236ea2d4c95f0897128c73c442b93060f5c4af438b813236f45f78d1e8133026405a84570dfa06341c5843b12c50e2e1e9864b089506361f883e107a610aa04cc34508ae1bf41c983f107c20f541e98099093212dc25c85a50912148c494853505420bb431980930a1644a44b984490ca6181c3239203130a0dac1b7812309423bbc186849f038602dc3a487b10f3e20a43ff818d0a3e1a6c3fa86710b560e2c49940b7816e02f4074817511b5048e1b7865305da0a840ca81bf04ee06343cf87a10e921f2405b80bd073a236c0a983911be902661a284570e02026422285a9066e441476c86250c7619ac2a8843b12b6247c474895d05da065409140998dfa24a404c844512c50cde19b891f012622622d4c95f0132249a2d2c3f107c20f4c25c863d0891168e2d189950e1625fa2d1c7010e0625e2193c3d507a60c9c15f8f7e8a6b0fc401381030a6a03fa291c5230dfa1bc44d1442b885612e22d0c6570cea012c42c459f87a6110a1a9c6450cf60d4c360452f87aa18ec2ab852e836300a400a81b10371164622c896c8a2f145c22b44cd87a613322c4c63d0885160e1ea85818c7614da2b9c3d50a5e14dc2ad913a8acf18e433a86be8aa7115c1f883e1002a0f4c01388c309721bf44608533831602d431e85328a9711744b745478c8611222a2c3f307d214e61c091b68a6b134c162453381561122026c01d07d20132289c51313361c244bf453192be048632181208a47267c375899a84d30e44134451988ae144c37e86eb20f2267a28bc6fd10f9144e37e870312f9142e45186fd112d1336266844e89d3195c33a8858831b0bb40c644e387e60fa41bd830701ca173a260c6e510f90dae1b5890c8943128447844b587aa00a400a85a90c7614d20d8ceed0361127e24f898c8943239c37e88ee893f262c37e8944893b0fcc1f8830b190a0f2a244c489132a264437e894888f711ec43c448b8916))))) (q (q (q (ReplayFast.packedGroup 6 0x6d20dcc095030e417c4358385024619d432b804d07aa0f4c0d486230c7206d622d887c8353025416780fd04de09fc1e4835b10a5061e0918457012a22140c388790dda0626871887c830f10d409180a90369048e04a8029002a0074013872b0e4a062205cc46d19ad01f60de824a809b10d404a8029002a0074013884f009a048c442807d10f202e40b2c72b0e4a072205cc09508ae1bb443e8f870ab602da03ec09505321ca40c380b6809b213c04a83d50172012c77787290e42138c22b887d009a0594274404d910a01f43778fbf009a21ba05cc84f086a0fcc1f481a90b8a02e40dac47110f906a62a281b5060e02541f983d5003a0fa43899045079e40b47df81a8836b0fcc1ea83e905320a340d4c5c91e06153c05b41878ab216542ff4165812a1914320860505320f54777804b00520054091871d0e1e16ac196844706b6088c0dc8295120623e447b88ad12020bcc0e181870ffa1fd204bc2d9078d025604b825507de02540148015003a009c371884f110206a439687150e5e14bc436888510c621cc17a862f02ca0d1442341658cde059442341a987de025442788810dc600a400a801d004e21f417d86270cbe208c3a381b510c6211c1a281a91096070443581c9068a1b8c313865f10461d1c40d87df07a61c6c442866f06f20e8434b846910ce045442182330ff2216a0dac1b507dd09866cf8d7d0d26363a12ac3ef0be6025a0dec4bd097e06f443541e7835a079a129c1791e910656427885b032a21ca125c4c3109508161f98015004600741f4802705920af42e241e9909e21e4141886283cf0f542d34095812a0fba0ecc6730397461480b418d898a14fa04cc3d503950256440809907a602541fb85070a02113c04a872d03b221f404a8733012a1b8c2328471127e25540c68445124202441a0823283b3005400e80531b0906fe1f883d307d2113c3b280cd09bd06f61e980cd08a102662ae8099012e06d63998029002a007401381c8813302642f181bd003a0fa40da8f5d23e223720dac863037e02642f185ed0dc615642ae83d51dde06f40148015003a009c440887510fa21cc0da82f90cbe20643fd826710ae0814442871b039311bc43641c187a6114a0dfc55d037e0694431888110b6063c8b5887c837f063c2ac855d07aa3bbc04c86e3110221d443e887310c6214c31382f90b0a144432f87dd0a4106f6440809507c20fa47c241b587aa189431786270a6e26120cfc3f506f903b607683a6832703b44a0419184ae0ab20c3c63704a905de1c2818682cf0c140b340eb823a03aa0b9c2571aed03b61b480ec8177034c05d413f861205ca05fc0bf152104b6209906682570ff462e4123870a45f204ac6890129046e79a90b281e701847de40e5a382371206ac4fd0e6d033e32a86c6817b3ca48c540bb805e3fba05cc3d50aa9025e4408095812e025423d8456812b025c04c809501760fc41e983e901720c1c14c837b07860f3c4cf83832306114407940b9812e026404a80b9017a0c247f385fb025902e604b8099012a02ec4cf80b9123a035407240b9817602e404b88f3023624ac4cf82fb0096026404a80cf0612048c1e783cb052e0cb40c889088247092c323847112d1046e05d8097133e012c04c809507e60fc413086490d0e2164174800f019d02e604b80bb0172267c08d847d114e44a4079c46512ed035618480cf88fa229a05cc099012a025c05c8309017b21f423e884281733f9c05b83850bd61b7c36d89351ecd025e06a8097015302a405b409781aa02641858655012a02ec04b849d07960b641c288590c76046a04bc09701aa026405d80b922e2046a05cc09501320c2c15c865504de03f412980b901aa02f414480b70c7602d42b940bd8caa09bc07e82530536089c2c180b68173035405e409788ae00a400a801d004e04ac04c830b012a02a404b80cf06f602e442740cf8152012c32a8099012a02ec1f983f1023624ac31e8261027d02e60ec8099012a115c1f883e10052005400e80271fce0a5c0e481b500d621b44398853032616140f384b709ee3b4a04bc0990616025407280a90176025c21a83d70236244c1c28fe706f60f2c14b88eb065a02e4480409781320c2c04a80e5015202ec04b818b0236243c1c28fe706f60f2c14b88e9065a23f405cc2ef0321025e04c830b012a03940258655017602e41ab8859012e1274453889111160cb47f382ef03220a5c44740b981520c2c31e81e912b5025e17880990616025407280a90096195405d819f06ae21642a8849d065a213c04b898912263f9c0c882971201025e1788317037e070448a40958132048c1f883e106160fdc06a84b905da025c1668094812f02ec442409587560cb401380d502f20fc40bb80ff0616195400e84cd019e0bac0de8fab10be02d40138015015a0fc407f80971196224c458891f01e6025419c40978546009c00a83e100d20fc407f8097066e0bf4251889911a2255417880b906760ddc17b42fd9ba203cc4254097854622cc4558887116a0ddc17880b9012e0bde3298f4285db009c00a8179015a0f8403483f102ee03fc1d88846859b1834454412b90f21bfc43640998132218a091c09910c6115c43e86fb017600a400a801d004e21b4423815307e2009c0bb817901fe212c44288430256048c42f412b81720e1422b86f910f2) (q (ReplayFast.packedGroup 6 0x381a12cc247024a40aa0c4cf250fd62d4206dc1890401002e030800a80bf100c246817c801700b40c283150432017c042800a80a307ec7a6805b1cb6470406d80e31e6e0964028425582320e5c34888090f8606a2127c2ab054a0b7416791ee82d71de40b5416d873613dc0b6424b80ce02240154249888a477c4dc424397ee3d72119c6bd051d08b6201911c8447120c2544025802200920e4c57503910856217844e8417021408680a0840b394c12b8d54803f1234202825d096e164c00f87ce81ab13f406a41f9a3aa1f3a0f4c2471d25079e77f82371d8d029e0e180a68017002c1ed90a283b70c5450841d99a22095c726405f821a021402f8185062a1cfc3b1893083970c543c341c3882a070a0e4c49102a9070e248857902a9070617482e3028e199a07cc7610f1203e20b2c415090e16f4202806302ca15e41598fa4837f0e548a741bd835a3bec1cc8eea8373472407241b58112301c0ad41b19a2235543518d26835b0e5454541a9843e0abc348834a834f1b44689419b84b60a6c14e83a90485005600a8346832f00541054195802a3e720c6c01523a5030e00a80c2828300540a04189802a3ec20c3c015204505f600a841882ef00542e04167802a11320b2c0152081057e00a867882b700545fe4155802a0fea091c015034d00ae00a802a80a3395c45f400f801e0142090c2191e55046e84f91d881ab035425940098ade092410a90bb090600245fa40df871a3f4413540cb8d0a0ca205cc1f90769000e3ac8002816f19648d240a98432066a007c0d9001d02962b782490fb23972051c35d21c9027e3258f98813302645818b1904f22c7a04cc099160209ec584409984ee0a0c58d409782aa057c0ad815714d102568978063091a01a203ec48302364082034c015011200e480280ff180e053c13a80c101963f4c06f80aa809b10dc21d8e748007028c001809e805300545118bed049d009e16a892c80472134898401d87b23db48ac4015802a0fbc01180a9003a008e09083f6803b02dc011801508ae02941f780950c82007200ac3f7002a02541f983d507a60fa437187270e461c4401180290a76171403e82f9004e0a94322804d10f222142368373012e0e7c1968099045a188c336867b0d9e217c41d83311f46214c314806881330b5c65f8cdf21ca07c42fc81ad0ac1025e3e38fe30f963e8c011837300fa0be4014809507ee1c9c371865f0c0218ac36785ad035101360138023012a0fdc3938015012d009e1fb80950e22221403e80290a76008c1fb80950e221c9c37183730132009c026867310f2216c23681ca813301f4371809910b621a4011837300fa0be4014853b07ee025438887270dc621e4236885f0d9e405c48b860310320cfc3fd88530a7a3f14150409980460dcc03e86e310b60be4197891680fb0fdc04a872310f900a61fb80950e4621f4014809507ee1c9c43c402980fa21d432c80290132008c1fb80950e221b8c1ea83d3110a216c4278373202e40e4410833f08661e0c42982a70cf63f1431188570c8206540ed4099805202e432c802307ee025438887270dc60fcc1ea83d307d202642a785cb01fa1384091885b10e6214c19f81968247008c04a8fc5050e10cc77540b980460fdc04a87110e4e1b8c00a81e9004e0264026888510b616ac1b681d8812f07a4180802680530fdc04a87110046196432283d507a60a94311867b005219b4371809710323f8c44282c10d9e2e1442b4097812a196432283d507a60a9431186a100460be4371865f0c563d9c433407d87ee02543888727024621d2034c1e710e5013604a885f10f23f1413d885680530dcc1b68938804f214c140887880470054431401d8b42221200ac07d009a025443380b9003a250c17f8177108600540b383c910fa1cac23481bf10d5005603e8095003a0bfc0bb88851f6602e402688671286025c42383e1002a01a41f883d307d20b841c18c07230605f44258451095e0634435401d8172025402688670c86211c03e83e1002a01a41f983d50052008c00e83e9004e216c2cf84af10da05940c382e305b20dfc630885f04820cd451d8852830f02e404a804d10ce190c03e845707920b3c18584e910fa1bbc44240b9812e025402688670c8601f41f0801500d200a400e802706b20ef41ad83ab10a602e4436859f0d7a0a540d8846e8173190c00a83d3004e094c257889c812f025402688670c86211c03e83e1002a01a41ea83d3012e0d6c42980b902ca061c1e782e30c4642e47b3418786b60d6416b8307044644ec14a4165812a0054014801d004e059205cc09500fa0b3c16c804b079e1cac8c8409787aa0f4c1e681890172188c167809681730b5c17183c680fb0f8400a8069009a02541f983f107aa00a41e9801d07d2009c13781870e521c4c39583c5077603f4433886d110a211c43c864300fa062431186590fee16f405c418987e2009c33d86a1020626020c3c26f012a03f40c3864309d222140da809508ae1bbc0c441b5836a21ba090c09507a604820dac09507a604840c341a987a614c20c3c04d10cd048e1ea82050a850136026809507aa00a400a83d3003a009c0918457030e195c33a8385036a21b40dc887903521c14311863910f906e604a86750cae0f541e9804b0c4618e423741b5812a061c091843520be21ac0dc88790152) (ReplayFast.packedGroup 6 0x1eac008903482430d742d58d4d04ce04820d3c4fb14ed048612689aa820f0a040b7409b86b22fbc85a809a81bf3fd41998d688137054c073836901360a140a980e70242037c687811f14621d343c481a681bf09342d580d301be10ec17f8d370472099c694821314dd037e0a9811f020e297406f8a5e824310346958d1506760482142c40d1a9a3444693824d0241026e0a980e706d20dbc20685ab01363bac68b8d2d068a048204dc37101a6026c119843b000634a204dc2af022600b40698d2b050a026c19f8d73037a424c6b843719a2a343c10f811f1fea344a1b7c35d1a9e35341198d2686d3054c2fd841d0292346406989a7024a047c699420f881a15bc1288185041e01e2165c40505961914325911286bb034c68842f381a60bca16fc32d02a6047c4e682df13fd0a16886875b017508ce1ca811f021208ca13ac095081e01d2119c9531461026e08f8085013505ae092816b200507767cf90b5071106fe2fd81f1006e3d347a5911b084a011428080e5238a198488240999c560c0404c81dc814b17cc727409999e636ac0a9835d1c5e0a1429485ef03ea3a8411983691c2a16ac1338c050bde107481781531c5a049480184ef01321d3c793814904ea1de47ea82c1014a06fa1b4c5ef079a1c941608882850b38bc1fe8369049a38c42b585d5050a38b4801875100de1fcc4a78e5d1c6a388c07885070d6a121488f8dce86db141c8ee42859c62093420788831c6a381c03b82170f2e0a121b4ce1506bb16ac71781ef006e17ec7a5911b008a0d3207cce311c6a373c07c8e2c83bb077467940078212001a0eec30106ba36ac71783691c2a17bc20e81dd11060db42eb8e3486db37dc126840d1c5a38d4092839b04b640aa0eec5ef083a0fac0ee85d71c6a0ff428386b1096d077612685ef081a16ac0ee8e2d1c6a0e6c3668a5483bb0fb42f781530a0e07741088e2d024a13bc596902b1766037c1ca825d1c450da670a8e2f06d2103c4418df71c6209341108e350f3240321b4cdf71c620884716851f1e8e400a1aec35d006a38bc2fd81fb1e96016402280e122110d7618081530b5638bc2fd81fb00b242441a6c0e506224422090c11f0176157c03c400382260abc0018120860301ec1808bef1b010c06715807b80f60a2a0cbc4fb0256065c8a342ff8baa0bfa145c28b1bc90bf609591470c863d04134428b97de35120dccd3d1a920bfc6a0417f8bf642d401981fb1e9601640a8c045008606e203dc35d00f610144248509216a323c7d3907d118a125c21280111022469c2fb85ef0c860544855810306b60da203dc35d0a1236ac145835d19e6142421285fb1c2a093402585d1092e231449a8365081a0ff42d58e3105fa37dc0fa80371e7a446c463801b007e011402180dd18a247148558c0308be12dc82486890d760c04224817f0c3a04742a4807b0aca1d343a8851d0daa1fcc1a642fd9c6215ac28484250bf638542e8849707fa0bf4259436b887636e21a6c58f0b6a085c1a6436982fe060c8d089231ee109a613484da86bb0d74789436784ce28021aece2f06b321246c240f9881a13b407c43578bfa1ea2134c26909b10d361a68e0a813f2adc04f8aba86a3101488f409b82d2445c04d434d8d9a384207cc48501f10cbe112843d02320cba1a5c2e121990d1e603898081533c3c70880a91b8506fe6dc81bf1c450b3e1678e14815304843bd80a8868b341c1268d7e841b124c0aa41b5938611a44d24129929e35e207cc05d0ad63f240944075891a06d2003c315023e03e43a68075000e001407a820c86871cd47b240a5880612340529112868300e40318f691e620f8c034433f810a00b4157810d102e1d8c3ac9080867709446ae433989320e8c6da43378646114424a80fe866b3c1c0908d64815b02b48f58c5b1055000e001878a846b124c0da41b7857608d48a1828d036e3aa47e3831f0d720d9a199d00d100628c2146c2bb05190c161828524866317548b4824d10161e744a7432f8d26147c1ec832f0fae0f6c8b0432f89560f6205fc11709d604941d99002804b02fc01243298f36203a193cfd306a202b2192d1ab14590c7612682471dc50c6e123824d1dcd0c061db83ab05d500c60188300862f1d6441b41f9891a101487d84b70d5a07e2186c4ef04f105ae0b5874e860b301c890915e84f3102c242810904f23d12180c51f0efa0f6217fc56b00390bf621a801c81e303c480142f5886e0f643f582f485f734840698d4885f3402c22a42f7890215b43d641bb824a06ea17ac48109ce1a4c25242f382262982147c5c9051e3e0a178c11f1e890bbe76682af1cf50bb651880f18ea603c216bcf5b0db219fc0aa40a583c60552030c0610bae102405242cf9c0e1b446fb42cd848e3ba2160c3df1509077620181dc857b012c24740f180ba03c20a0c067028109f62068f8c84ef0b9c1718263016d09ce7158db9021e373a138c27104ee238413988e284ef09f413b88f484e323ec472827112150ae630c8f6708c50ab64b88f8112221c2452c42a3935227dc23a89ec85430ee45608ac506662b0a14cc391005108f611e89c4852f3e04892428f87220e342e5428d811200f45f580b2831304540c442898d0a0c92143cd6f1dd6046468a427f807243d213dc391208907860f0807e84f31dd43b987610e9612ea12dce150426))) (q (ReplayFast.packedGroup 6 0xa242e1408d887626e203dc09b011900b621b8224801f01ec1148cf300e201ec13780fd0b5600dc0f7802d013e17d4115829f05360e047d7826d05ce003c84d409f805a01ec0f7803700e208a404c849904de03f400d840d0b56027c2fd81bf1e96446c8ff842523464704022804301c2143c7fc83c11ffe0a740cc8387020a055a04fc07b045238ba016c07b0452006c2d58e2f03de00dc016407b803616ac03085fb00f605fc04f80e51fb235446c384f5086e12641ec81210fae1f541d2878f017212b48f286a51af503962d5801b02fe351205cc51f0b0d027e00d807b0b5601840bf8071003e360203dc061081a0174038807b013213d421b809f017233ac676856f04a2016c67480e519ee049424087e30ea601e2072c08903be07b41898106817301c404c84990bf609bc07e801b0b5607ec01a8425234601648e0805501c23fe402280e5225602e4888840f02f60b04758822f203e0a740d383870542388a05cc071013210dc6fb8e3107b21f5c3a18df31c0d027e0308cf300e2026424c85fb003616ac0fd842500b2424404f911101ca103c8e48eb1024d027e0fd80590bf610940388099086e01ec27a801b013e38c40fd91ff00b217ec8d18425081a01c42d5856b0a3e0f64090805b0fae1f5424083a50f1e161c25680a1015203fc8988faf017102a66e985011bb502865f38f0e813f01c404c8499088a10dc03d840d00ba36cc6ff81150ad640446fd85011c02174c3468c11029a465a030ce2f17de361202dc98f22cd00b62fd8f4b02a2446a00dc05b0472006c054840d00ba00b411b80a1013e33dc67784370902139c676856f00c207fc80887af19fe1d0c1498cf1067a057204fc02d003608dc04f40a1805a016c11c8499015201c42d591df088a38b424084e7014233bc126826719da2eb403080f88143006c04fc1a91c5d00b602d82390932006c0a9840d00e216ac03d90b5213200b424084e704ce027c22280a104a2046c21b8061175a03cc2868d5a82371114143804d1575028624c84450b5601c41338d5d1abe344c126843702322aea04fc07102a62fbc03d402d8036054c038807b213242d402d8239015216ac78382670236355468e8d711aca0cd40c28439005a0abc08c824d043e1e2c3c687590f4602840bc80051b3a09f4286809f2335046e2d5805b00e2099c00d815300f642640548f07216a08e424c8445086e3bcc126811b05de2e6a02dc01b00e216ac0f88229038a016c67c41f18036054c0388fd900f507161ff81c480b708ac2fa81ef224614b414d83bf075e016c887804504d906a61b285ef0a5207d42db88c71d422184160405b83de08ac01b81a91f99006e00d805b1b0d006e02d807102a6006c180843703e21204090901d1aa107c60548d8300b72fbc00dce310036016c11c84370ad602a4206805d19ee120427387af20661fcc344868d0d2633fc6788cf919de14342fb83bd0e7216d202dc01b0ad6054c038805b00ba0c0421b825b0bf607c48cc825d09ce07fc3498cf084bb006c0548cf684b733e400dc56b02a601c402d80a900ba00dc11c8499086e38bc1b281f52236231c00d80dd18a24714222845f09ca38b40ff868d1c6908e60a980710601089628f83d9044a1632054cc8f015106a60e6826c8153054c03880a8816f02dc1474197881e065a0d3c34706bd05e61cb817883031044812417d87fe05f20bdc4111f6d01a6033806882f304640d441598b320af2054c07b015233cc1268099093200dc281840f1c5e07d41b2911b0036231c20f91c501ba05ec8ef8445175a11dc5d840a982b233e40548cee82b3026424c807b0b5638bc0fa8503037e0d9402c8efb086e037427990be82af38c47118e0707ba373a093c34b05390486206805d0ad6048203dcde500b7049c02d8df701321034716848101e6381a02dc07b00b6049c7788ec5081a3bcc240825b1daa09442104137888a0d9a093c07b0a06103c7178127026e026421b8ceb05fe410c67d4137849a103c281841f02f6280c2358479140226ac06e8444824f38bc02d807b01fa33bc207850306ca107c77d865d1de210dc27990bf006a03740938137108a0e140c040a98bf6267202dc05b015233ca07cc50d19fd02a67af8e2e80b733cc07c8f590bea01ec6fb85ab23be11148cf8e2f2222436c8e881fb07da016c21285f102f214742ce8f4f0152435418740f980f6026407c8cf90bf643dc8cf899d19f613948ef840d00ba15ac67b8cff0902446207cd1df088a055c2fd836503f6267421291a300b647fc0ba80ff01f1055e0778a89145904863ed83d8820f0474107409b8bf600d47a581fb008a0d3402c407b893201ea046c1fb0bf60164212834d0a12424200fc30101320d64202815317de026c246801f225e02548028c0709f6451c1aa882c803f07740a980e7024216ac0ac801f04ce02346898ffd0502348408e908d0ead023612680d30876297c17f808d023a055c8ae86c914e600441a78f30811b093451882810e9e35a43bc85ef04ba08e453c84e5020e29ba00fc15301ce1014165801f034e047409286c91a3a023427d812b0a8e451a0d3c2811a25007e246840500c60bcc21d82ff1e16069c0928f07081e13ec00f8154834f0a046af41598b5634540698d5d04a2099c52f8281024a05640d38d7085033fd410782110626) (q (ReplayFast.packedGroup 6 0x38ca003c0fd000e017203ace2d043638d2003c06b000e38ba02ece3100ea36e421b811500ba38b4703840b0ada404203ace31097a111421b84f500ea0b1c56c850100d21b1456f407580d617ac21285011c6a36e421b8115005e40643f487590fa64434792851d1bee089c068406b80d633d460d806f8006364a035ccf30006306c21b90b501ce1114691801b022a2992007c4dd2031001e007800680d31a4c34680a080b7070c021404587fa3d4c03d4043891a019c159903c8077000c77c40218006362200fd09507a1006e0698d22801f17ac0f784111e7a446c7a98045008603841f291c280130ff403a40078bd607ec8ed819b1ff1000e03880030602002424c8445003616ac007807104ce000c003824d215a399a004c01f17de007c01d8b89000e000c00d840d00e234fc6a1802100123a2a01dc01f17de007c20080070006003c00d8d491a7e175403b8437100206e48b490af1a85007e00d80031bc9001e001800f003635045f78178800701c4003803b00b60574001824d0076007c007801b0b5601c404e405b807601c404c4003807601c404c801f000e15f4007805b1cea01346b78ed701a647d40f380031dd5016e01d807101320574003403b80e2003c00f803b049a10dc24c84450b560d9a01dc01f0932111421b803b0b56003c03883668077003c1288ed4803f001c831801e804309fc4c98b89080e2fbc010840f020d0086044803900d20c9c84391210135007e038809902f2007c27a843701ca373a00fc007003e12640bc801b00e20224813803b0042016c24981ed051a0474518874d0f12003c1674021804215bc703405b881a382c63681b71bf6084c07991bf1fe900ee2d5800f00e2007c133808909ea05e41268ced140615bc0108cf70926077c0f68501180e0c4c08e8cff041e0e6c67589ff04a6457a010c40d00ba29f4801401f89ea05e4126800f003616ac03882670042007c7164021817e388a00fc06f140614040de400780762fbc00d800f000e0934010803b00b61264038801f225a3c2c1ca806b00c60bec6908233022634dc0b581a71b3101ae89685ab00e2099c5f78f0b00e2027c16f8d3680b70084003824d001e006c2d5807100b6111403580911d0101ae01d8bef0042016c003824d001e006c2d5807102ae348202dc03b004203fc02d8bef0075016e00384f5086e039401d80211a6e100402d90af1e1602fc0828d9880b700ec01c8021000e13d421b80e51a6e10040358211081a355c6b480df237e03ca01dc07102f6008401d8445000e0934007801b0b5601c40488dbe807701c404c8021000e13d421b80e51bae016c01d8021003601c404480a91e160aec14691431e66457c8308493092a41d4813906b1d52188c06c864305d60c7c2e1820306c502a6003824d001e16ac038832d022e099c1208329154901be50189ff0a020f3202dc0710b56003c003824d01ad00ee67d8021804201c402d8499003e00ec728405b800e0934007801b0b5601c402d806f013b111473c809181a610ec0a8406f80b60084003840117de17541268091066628c46a98751215e01bc0944091823a047c0928d310d46363202dc021000e15ac126800f003610342d5807109ea10dc02d809d05fe04dc19885ab17de100404890af1a5a04147834091880200e40488063186630d46938d550362353c0448f33081e124c056812102a90086038817b00e202640108445000e0934007801b0b5601c421b80a901e2280408d80f9a23638ba078c007086e0bfc6fb40a9886e0084222801b01ce26bc0698ce6804301c404c80070baa15ac126800f081a16ac03884f5086e016c04e802104ce37241fc8ddb01522ecc2fb8dd48043001c04e8021001e03c407c828d092638b207cc24d0b5601c406b40f1800e093400785ab00e2099c120832913cd027624080f0804301c404c856b081a13d421b805b19d2001c07c843709ea003c038824d0b560224799802103da047413382ed136a280c500849b0a0241ec505402181f210dc17f8071003633ac182847f01e233da003c00f1dee05e45f78179000e0424007849900e2007c8968eeb06b2008468a80d3022602746b8840f034e34ac08f80bb0eb21ddc44181bd02d1069e27d912d080a05060fc8196813b003c24c8071003e44b47758113087600bc04e4109801e3bc40bc8007001e042408a8bef1a2904260038179001e006c5f7804d088a039c68a80d314c9001e2b58179001e10340388109034e126400f912f225a0844775814117de35740038d2a8283101489684870d4602240a087cf09a20d420d3c179001e069c21b8bef1add069e0bc8bef02f204242078401007215ac0078021196a006c20685ab187235bc27a805b1a561a8c0448493015a05547b381219d5215ea084c00f003601c40d381210932101400f8095215e3bac0848bef1a550486007840117de35c46b78481086e045c0908eeb215e35320d3c993001e069c21b8ef0834f0174206800f0ad62fbc6b890111add05ee24c809882f3003c70a415d846e007a0abc0d3093210e422281519402046c4d74127887204540698feb0003000404ec0d30139046e848826b05c20b440744107971208d2082c40f028103fe5f78d9081f30cc467840e5823e459c8078a3081af099c14a80d68173103c106409f880209d204dc08901fe) (ReplayFast.packedGroup 6 0x40138039081e08d201cc045000e01a400d8005000601bc6d180030376366a013c045000a000c6918005008a000c6d18069000e001400d8045000600e46c9401b800200140038003008a006c021826f00e2099c1ca8d391ad6091c16f401b808a01dc200806300020014003800300e2009c8a48197013e006c0738043072a01cc0358a6280e71ca420e4027808a01dc0008005000e09bc0018071012a006c0738069072a009c035c1131a45009e53183cd004e255c283833706a229a453390e308c229aa034c003008a00140008d7e808b2fbc03b4043800635fa011c0031e19000603b84011ed2000200fc0031e29000600280031cfe010c069806900860004002800704de01c4011811b0006111421d89d11402047c0f4400180860014003800300ce000402284010172007c5f7801b01ce348c21d826f00e2099c5328a75022a0c6a034c445087626ba022c005000639fc0018005008601ac222808c8003010c0028007000600045f7801b01ce01a47418e871d0a0114738406984de01c413380031b26045409382cd14bd00060028043000601a403580d3087601cc0008ff280e7000c721406b822a38f2034c0031b81010e03b899307fa0014034840f090e010a034c06900ee2fbc0738003000a006c038814900e6269a034c00500d601a403b800704de01c403c83c304064574364834f00221eaa03cc0070006001403b8bef003601a4073826f00e2099c001807914e60e6c6d340798006091c6b54077800a0172035c069091a0ff40354073823e0494752406b881e13ec17e406987fa0db2021c4fb22921ad403582688073045c27a80d30872024200bc437006100160218005000e09bc03b840100e601dc5f78043000a005c25e8007007206b44c986c5144a016c50f82610bca288403485d91e161a446c840699b4a01a46ca40398072100403185e90a02029c127816480ef33cc03c83e507c6010c0028411002e001c137803500ee0f3401385e90da614047d088b70a72171406488d321be20740584077800e0014021807900f606b403b407b87fa0f8c2f486d30a023e84422888d019a3d4203cc043000a001c1378827035a026a03bc26f013101ce41383cc80b713e427a8d94808700140218f0b002e001c038805b17de36641a084ef024a09e469b405b9c62010e00b8005000e01c40218bef0682016c1238d83024a102c03c874d0ec235dc8048d2e80b734a46b28d5f023e0c32021ce07000e010c7168045848e0494205848100f23dbc3a64043800a001c1378241048e085c038804305560a9c16e82d905b603ac85e8b0c808738bc7158005000e09bc12082170822005c0388043110605240d683cd1b9e047c5874005800a42d400b400599e60114003805b00f638c46e7811f021624f403b87e51c6a1d2c79a882701ee0f94002807280f7373c085893d03ca38b202dc017006a011424c8411000e09bc03880670112409c8308e2f0bca01ec24981ed051a301c09d82771c26063417580b70a8245942bb805a80f738bc2f2801700e2409c0228499000e09bc21b827700f638b46fb8e071c620f6417b87d080f707d428d828d22863f1c31e852b0ad101de085896b0fce05b2022ccf31c620114715405b8b02158a022c411002e001c137807107fa016c03b84e5120e025c243812b229201ec0e0843f0d52011436b80a109b644a446982dd0786225415940a18d5200d4137884d1f76051c16e82e5010e0364159826301560aec051820104e1025e1fe84e5120e13bc78b4077800e09bc00b807100b60ff42088077090e13ec095914900f6070421f86a9008a1b5c05084db015244a446983c3012d028620883fd00b600d40a380a1010e036415482bb015502a621f8487006a136c46a83e702ce0aca050c6a9006a21340a382dd010e036415980ab11fe0aec0514077802e00d4003807700e2016c0a484111c5e17944418dcf023e38d42ec8b2908ce11642328a6d1646062c5994077889e31448eb405b882212348f6804300ee016a04ec2230fce0bc204dc3cd0133090419489ea80f7121c06a406b87fa04ac6599148808b13ec24388df216d005e00b804503aa39f200bc43b00f6039c00b84452105005e03d800700d6361c2f2841d002e360c6c58d61024a0e6c2ec820880d7005c03d80d3000e367c6d0839b09f217640358d35023e02ec88b816e80d7367c0228063000e01ac6cb81a31acd02461ca917480f72fbc022cdb91c5e10ec0698045088a001c04c8e2b18ce38c463485e509ea04540808dcf0926026c1f28091082a1b4c164807a8137209c71a83f91c0d026671581271c5901ce2f485010da620940398318812338d41cd868d02e101ee20a85e90a021b4c4128a7f06320664062873a808b24d420880071c5e220c716840b1c0e38c471a82170736176412c4007800e011401d407789f616f2035c40500d613ec0a0406b81ce101427d812b22921ad432186631e822a0a022c00700d63854003c00700ee000c6c4800302fe3c72003c077000e000c67e80451c8d010e1fe841100ce123404486e122aa301c0ad814f0642448417482b3008602bc889850706a501de00384110bd6442a02dc4fb07fa1044033805a800f001c01d80071c2a01ae0ea8ef4800f000c035800700ee38f40bf8f1280ef306c715400780d62fbc003805d8006)))) (q (q (ReplayFast.packedGroup 6 0x3a05cc01d02ed02de899800e816341b400740ad803a059a040c081001d02a6099800e814f3d7400740a5804217fa051c0211d3102860108e76813f0084132409d80420f3204dc021079d026600e812281230084120408d804208ea041c02104010106020800e80ff0084764402b803a00aa03ec8cd001d01e603f800e80ef109c0074075825e003a039c131001d01c60108e1880df0084701406b8042386a034c417001d019e209800e8047003c01182f880cb0c440cc400b801e0074209800a8093003c02481c7084d00a600e800f053200a4466406385d20b8c0a5405b804208fa01dc00f003a104c27d84870075011e8f4800e808b0b548004043801e011c09c807e807f3d540074007800e003a016c00f005a00040198192805b014401381110491009e3e2800e8047050c3b24021801e095c000401d80ca003a008cbef0001003e0468072801747c40af8426800f0ff47aa400380ca104c0aa400199e6000c20080071aba00047b48d148003000c003808d000235cc11b8d4d01220abc0058d6f013234ac78287c51a8a35c41a18f3b1ae9002e0018001000e35cc04682371a9a02441968413132604f468a8d2b1aba043404283150016061410c803f1eba01fc122811d01ea081a003c08d0826009c6c38001800635b40468003000247940084001800e08a485a808d08260074022832d0042008c6a58077001e0d5c7b08d4506860002011c56b0d2600b2007c08d1a9601dc6ad821d087a04642e9800f00f235147828d26800f023400e81f7000d00760018c1b1ad900460b98eea800710040d780031aa1001e6a2808d082600448854003811a000c8f191e91a8a00442f28d848007000c02284010045000e0018071013a478a001c51f08023da402d841300863514003818f23c6107c2e884e500c6000c2f2801d087a347a00ec51f04420f6400e87d707b60e940c48f891a49018e2fb844501de13fa001c51f00c6348c8c680031b4d018e28f82210ad63ff47b18d1280b710047b480628087001c85a804300b601d4031c06900ce00c621e803080b742d4200800708263c1402d8d211a6e3dac08e8889094d016e7828413216a10047d3800d1ed63d7428f811d048a016c031850d20d9018e69d875f1a49016e28f82210bb23e243e688051a261f4c88a40438802001c6c8806f008a104c3e08fa71b2a358c00685d901363d72003c06300d60244203832d013e104c050805b00a20dd47828f69000e1114021807d1a1e34cc12a8d3a80fb10dc0ed4043830a087c0218d8d1a62346c242808280b70284137806b013e104c048821f1a8a0e5403e805b0be6478a03ec091022e044c8318d1a80b7024419683cd00b63cec022405b9a8a016c203809100d610dc03e8d2f1ed21f14222850f17c90286137806300d6027c2098091065a101c052813d000e47a46a283cd072a25ec697409f80d6104c2db8d6681070abc086831503960d22028c503081e107c028840100e501460a185030106014409a841708460f8c42284db1ea20252041c6dd233a17dc6c2405180a20f8c282842280a3140c09a8083133900461fe8499011a104c04f80511a5e006c246813d180239440ee90991eba47c400885ff0486237408182d303a60c848da85150ac9014649a89931b06362c6c480511a31027e2f4804507fa141c836409d9b0a17bc6c3407180e201d200fc41300ca056400f406b80e201aa04dc2450f99025636d8145012901e618a807881330214017843d21423f5c1054029871e00a204bc417039102561c788cc812301c420985b721323c22022c0451b2501c68fb8070811b2fbc038400f801e162a03dc2e723c101e62b681d1090603ea000c001040901de00081d880eb00046864073800236aa038c0011a1101be0008d0a80d70004672406980023402033c0011a050146366840909e2131a027c019001a02aa022c0451b0201440008e59196e013c07680331c2d01460008d8104ae397a022cd8100a201140208067006e16ac0c8805480cf01a45f7806680d316ac0c888d71d963ff47044067800236b2028cf13000201440338e610bde000413785ab1caa099c50340679b0244cc6688cd301da00cc71d405d87fe1e42028c00100a2397c2e891e280a3011471d85d1039d01160008e5e808700046858397072a36541ba8d46807705540cf84d90073124433e8154804f17d46824003822a000a00fc3fd0961000e11087ed2031000600f800100062fbc6c440219b26348c6ac832f1afd007e02e80019e76007c00081d51e35007e00090b5003e00842008f530932111407784370649007e000840117de007c011cf531b1d008680e8000800f1a0c06581548003001c6798e31000200840118001082237dc7178e2d118a38ac28f822106ca10dc0eb8e34804300847174023800203f470a8e2f0bd60142010c5e51339007e53d8000800f38c40008cf3000e037407c40078822000446291df1c5638bc1b285e5133a01d47038e2d05ee1f92000c00300023adc000800703aa3ad200dc067091a0552003cde50003000485a8006800b10441ff85df0ae2132c269815509ae0602000c0050042000400380050462006c0388267088a00ec00f8437063a280200dc849000f0174002cf3b0003001c00280010036009c0118003003e3c7c27a809d00063a7a013c0770802) (q (ReplayFast.packedGroup 6 0x10403c8039000b001404840038026001c0148023001a019c001865701fd000e371804b00ce010403c80a7018a00340238003008a001600287be808b00d4022805b01b202fa001c29717e6132c20d85b90005011e01a804680970034033865501fd011e03380410192036c05340458002181430786be804700a400a80010dc6143c03382ad004618e40a680b510c20d5416a80af009e03bc21684428073010401a802b805607340104015802a029a014c0450072019c371803b00520b141ff836300b606ac0d081a5056a030c02b403b800200ea022c0010072019c37180450077009c088803a808b433c13d807c8077000422289b7137201341cd914c80730004371801b007200b4287403980021b8c01c804d229a0e6c15689b7143e05340b189ac807300042228a37143a1bdc515401b80021b8c00d850f0047008c5138a250dd2287a011c02314b61c0c52140238dd61bdc520401b8002009c08889c7136e1bac4e24013800e019c37180df013a014401c80e506b60c2c184801b0046007c00084450dc6143c11e8013058613e48a680931cd1008e000802d0dc6019c01c80510612007a00dc00100ce014418480df01ca006c016800100ce013c057807700f23d9c26992030849006e000806700a20c2418580eb0a1e0ae42bf40158002019c371850f01ea16fc2124007800e27ec00a89eb0dea1bac37b86f113ea27e44f889f70e4244ac02c40158066019c371800f80a200e4007400780ce1b8c00a80070051005601980670dc6006c00a89ea8037000400d89f5083627c41ff87090e06008a00dc00107fe006c4f587070e02008e4fb80f713f1006e01980670dc600560438051001f0c2402c400780ce003c05c86d7019600542df84d500f9000602380010082019c06480a707fa00347a9802101da0b9c02c80ff212100061fe8007000202c2004c1cd04964242000c50709f6010403380c900f2029c1fe8009000202942dc801a803f00d402b4009808201842ef804b080601ac03385f3014e01e4064801f007600cc000848d0036010c00480d3020203b4173805903c603a2000cf3f008a000402c803722f10026033822d0012017a00fc06700c2196c2678095004610a400f406b8bde0186201803e80a3037c04d403981be00e2019c047002f005c017c0b700c1005e008801700a2019c71d8e410082139c03c80d7023a375c25380ad1b7d005e0198437002e010406b806b00de00bc17a83d901a21f543c7821b1ef2033428683bd0306037400880f280df019c0208079023a035c0288071014601fc2008f690a3e1d7c050406b8afa0044035803700de01040538033086e01ca00bc067002e004402080c900de003403a804918d202ea03ac075002d01ce056844500aa019c03c807301ae032400680490d3a02ec3098655011e02645ba846516f9005e0198017010a00be008802f00ce010403c803309ce10dc0068ecf193e02b422280a900b205d456c40a981f603e40544085802200cc00b843707b21f543c78f79005f02140568272802f10dc0288067005e005c1ec87d11e6a02140208079023a004405e80ad1cdd02f63f78dd2805f01440178e91010b010406b402f886e0144033804100f2047405e8e6d005e043c3f784a7010a0c5c3b140bd80a23284059c00d017900ce0568033016603c478940b3814e09140088df907b21f5c8b98e08815b00d406e8000806700448ef400d809600341fe80cb009600348e782dd00ce13ec02091ed01dd003657c804b054a019c059803318f602bc00691ad00f100ce57c8c8d1372010405680b301ae00cc1394093941a024c4d740b385ba0aac1528af901660b64033804100f2038c8a5802d0295038e02591a2816700d405940db81da015206cc0e101fa015a063c21100da01aa037c03701c60002035c0e700d603c4722400b80820384005406b81ce01bc10b80f100d501be037821701ce03c470640c185aa031c06080d900ae067406d4081808602041754075806e015202fc06700820324053848d00be034c0768067008201e403a8103a1220162034c93500d200b401a8041015a31a407f410185a60b4404f40f1806e03c402a40a780ce010405340ff808200d403c80a700a70154148800180a6000202ac0550001015e02b800080b3016400040e381c60002070c0e1000103f60f9800081f707f400040f983d60002078c1f50001037606e8000806700cc0004035806a000201bc0370001010602080008033022400c400f801e03c205cc0690171019632a806480770ff401d40f78e1a159a002c0510009014e020805280ab010402a40578082015a043c38500730c1c04d40198032021c077400f8072003a05cc4c909a602e403e40f5a0ee435403e40bd817a0002069c06701a6008204ac4870429003e04a800e80430084121800e8007000c0074097a28a003a00ec01d012e003a00fc01f001d00e600e803880bb017400740058042001206dc01d0042036a079c021067103c600e82d681df0784007405f80be003a076c02111b903ae01083c281cf008414a4015803a0052072c0210605037e158800e81b300740ca40c3803a030a06bc12d001d035600e818681a705f400740d180423baa066c0211df5032e3c8800e809b008402640c9a3e2003a062c143001d02f605e800e817f097c00740bb9f6a) (ReplayFast.packedGroup 4 0x540a98393012e0d8402d80c1212603ba004c04101920022011c017003a00540a980228013020400440238002019c02080790192029c01e800d00a6015483580ed228624bc031401d802e006e001800d00ce332c07f40178022005c00980c70002111400d8067008201e40538017001a00540a9801d212246f4148805b004227b44ef85e9009a0a0c4fa401d80020074222801b00b60a8a00ec01b00ce010403c80a7001a00540a9801d002a031c02d89a902c226ca00ed09100c9006e0008067002a054c00380f1003600dc05380c70012406c00e89b280130104064802101da002402b401d800211144dc804d000e019c02080790192005c006801502a60e4c2f481b3013203f41918081226226ec32a81b48037000401b804100f2044407780c1018e26ca00bc001002a00440168001000638fc63b8dc300ce010403c80a7001a3c647d687e90fa6014c01b8e491c0202dc88a8e4a802b000400b828a80270ffc2f9803e800f000401640058002143a001c003018e02dc7178003042201b2001c001002e00440008013000e1b8c00180050a1e007400086e30a1e005400d804b052d0076000859b00ba1b12002c067004e00ec02080a7006a01e4011808b000a019c02080c9014e0034048808d013e03b41ff801d05ce015c29380248047))) (q (q (ReplayFast.packedGroup 3 0xc75f401380063aaa006c0031d4d002e0338078801300740098017003a019c0208035014e00540a980090bd20044034801900550026000800d00ce005c0048393003a033c07f40098046007400b80090bee02cc05b86592361002600b8023003a00540a9800b014e003403382b70012009400f804901050096033804100f2032405380d51e7e07344978020801700040058067008201e40648017006a029c01190b5003a003400a815307260eb407080091e7e424c02d832a801300d4020824b00f60022005c017006a019c30282bf004a0224021800b0155009600b82bf003a1abc3038067008201e401a8023216a) (ReplayFast.packedGroup 2 0xc00e800d002e004c018801e8007006c019800700060014277800f0011007e00f80b70029008e020802280170104005401580660052007c067001d008603380208007000c78c402580060332011c0670191000600084448013002450f401f80063b0200ec00300023af200cc00916e1005e0018e6a802b)) (q (ReplayFast.packedGroup 1 0x10401180a7005e016c06380330002008407681028003000c00585e9084a00041b580190e6204fc5388b7c8007000c00280f10029001600d8033004a) (ReplayFast.packedGroup 0 0x2200040788e2e8003000463480b28003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23039 : (runProg 6 (evenMask 217) (s23039,get4 s23039 0) p23039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h6 h8 h34 h36 h38 h44 h72 h78 h85 h98 h99 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s23039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,(R (R Z4817 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5793,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2915 57),(R Z6958 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4044 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1216,Z5026,Z1216,Z1216⟩,⟨(R u37 Z2278 37),Z6150,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7280,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4348,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1422 91),Z5194,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2469 104),(R Z6731 u4 4),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3279,Z7676,Z3279,Z3279⟩⟩,⟨⟨(R Z828 u72 72),Z4670,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1584 91),Z5480,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,(R (R (R Z6850 u4 4) u35 35) u99 99),Z2766,Z2766⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z4855 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z5864,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,⟨(R u121 Z2944 121),(R Z6981 u6 6),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5086 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,Z6384,Z2345,Z2345⟩,⟨Z3187,(R Z7384 u52 52),Z3187,Z3187⟩⟩,⟨⟨Z728,Z4440,Z728,Z728⟩,⟨Z1483,Z5279,Z1483,Z1483⟩,⟨(R Z2563 u52 52),(R Z6761 u4 4),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3301,Z7836,Z3301,Z3301⟩⟩,⟨⟨Z914,Z4730,Z914,Z914⟩,⟨Z1629,Z5521,Z1629,Z1629⟩,⟨Z2801,(R (R Z6880 u4 4) u52 52),Z2801,Z2801⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3974 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2162,(R Z6008 u4 4),Z2162,Z2162⟩,⟨(R u121 Z2977 121),(R Z7028 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4180 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1353,(R Z5115 u78 78),Z1353,Z1353⟩,⟨Z2389,Z6526,Z2389,Z2389⟩,⟨Z3206,Z7487,Z3206,Z3206⟩⟩,⟨⟨Z766,Z4526,Z766,Z766⟩,⟨Z1513,Z5337,Z1513,Z1513⟩,⟨Z2627,(R Z6781 u4 4),Z2627,Z2627⟩,Z3325⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,Z5586,Z1650,Z1650⟩,⟨Z2847,(R Z6915 u6 6),Z2847,Z2847⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4006 u8 8) u72 72),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1194,(R Z4908 u78 78),Z1194,Z1194⟩,⟨(R u44 Z2229 44),(R Z6055 u6 6),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3093,Z7160,Z3093,Z3093⟩⟩,⟨⟨Z605,Z4254,Z605,Z605⟩,⟨(R u91 Z1388 91),(R Z5165 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2433,(R Z6698 u52 52),Z2433,Z2433⟩,⟨Z3263,(R (R Z7584 u52 52) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z789,Z4610,Z789,Z789⟩,⟨Z1548,Z5389,Z1548,Z1548⟩,⟨Z2695,(R (R (R (R Z6809 u4 4) u35 35) u85 85) u99 99),Z2695,Z2695⟩,Z3443⟩,⟨⟨Z1016,(R (R Z4787 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1890 101),Z5706,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2889,(R Z6934 u6 6),Z2889,Z2889⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,(R (R Z4823 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u37 Z1972 37),Z5807,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),(R (R Z6965 u6 6) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1229,Z5039,Z1229,Z1229⟩,⟨(R u101 Z2307 101),Z6188,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,Z7295,Z3158,Z3158⟩⟩,⟨⟨Z674,Z4368,Z674,Z674⟩,⟨(R u91 Z1426 91),Z5204,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2476 104),(R (R (R Z6739 u4 4) u35 35) u99 99),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3283,(R (R (R Z7701 u35 35) u52 52) u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),Z4692,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z5493,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),(R (R (R Z6854 u4 4) u35 35) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1133,(R (R Z4868 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u121 Z2093 121),Z5870,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R Z6990 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,(R Z4122 u78 78),Z501,Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5093 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),(R Z6432 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3194,(R Z7411 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z739,Z4460,Z739,Z739⟩,⟨(R Z1498 u85 85),Z5288,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2580,(R (R Z6766 u4 4) u85 85),Z2580,Z2580⟩,Z3305⟩,⟨⟨Z924,(R (R Z4736 u8 8) u72 72),Z924,Z924⟩,⟨Z1634,Z5537,Z1634,Z1634⟩,⟨Z2805,(R Z6889 u6 6),Z2805,Z2805⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3982 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R (R Z4892 u8 8) u72 72),Z1152,Z1152⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6022 u4 4),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7033 u6 6) u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4202,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,(R Z5129 u78 78),Z1357,Z1357⟩,⟨Z2411,(R (R Z6594 u35 35) u99 99),Z2411,Z2411⟩,⟨Z3210,Z7507,Z3210,Z3210⟩⟩,⟨⟨Z772,Z4540,Z772,Z772⟩,⟨Z1521,Z5350,Z1521,Z1521⟩,⟨(R Z2646 u99 99),(R Z6790 u4 4),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3341⟩,⟨⟨(R u91 Z970 91),(R (R Z4768 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,Z5662,Z1654,Z1654⟩,⟨Z2855,(R (R Z6919 u6 6) u85 85),Z2855,Z2855⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4018 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1198 u85 85),(R Z4914 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),(R (R (R Z6068 u6 6) u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),Z7196,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),Z4280,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1392 91),(R Z5176 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,(R (R Z6715 u4 4) u6 6),Z2438,Z2438⟩,⟨Z3267,(R Z7625 u85 85),Z3267,Z3267⟩⟩,⟨⟨(R Z798 u8 8),Z4620,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1552 u78 78),Z5417,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2699 u100 100),(R (R Z6815 u4 4) u85 85),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3449⟩,⟨⟨Z1022,(R (R Z4801 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1894 101),Z5722,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u104 Z2893 104),(R (R Z6942 u6 6) u52 52),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4840 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5812,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2936 121),(R (R Z6970 u6 6) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,⟨Z1236,(R Z5072 u78 78),Z1236,Z1236⟩,⟨(R u101 Z2316 101),Z6248,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3174,Z7315,Z3174,Z3174⟩⟩,⟨⟨Z681,Z4394,Z681,Z681⟩,⟨(R u91 Z1430 91),Z5213,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),(R Z6750 u4 4),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,(R Z7719 u52 52),Z3293,Z3293⟩⟩,⟨⟨Z894,Z4712,Z894,Z894⟩,⟨(R u91 Z1598 91),Z5504,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2781,(R Z6871 u4 4),Z2781,Z2781⟩,Z3525⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3877,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1137,(R (R Z4872 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u121 Z2106 121),(R Z5968 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z7006 u6 6) u35 35) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z509,(R Z4140 u78 78),Z509,Z509⟩,⟨Z1329,(R Z5099 u78 78),Z1329,Z1329⟩,⟨Z2376,(R Z6444 u85 85),Z2376,Z2376⟩,⟨Z3198,Z7432,Z3198,Z3198⟩⟩,⟨⟨Z755,Z4502,Z755,Z755⟩,⟨Z1502,Z5305,Z1502,Z1502⟩,⟨Z2589,(R Z6773 u4 4),Z2589,Z2589⟩,Z3309⟩,⟨⟨Z930,(R (R (R Z4752 u8 8) u72 72) u78 78),Z930,Z930⟩,⟨Z1641,Z5556,Z1641,Z1641⟩,⟨Z2815,(R Z6902 u6 6),Z2815,Z2815⟩,Z3579⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3990 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1164,(R (R Z4898 u8 8) u72 72),Z1164,Z1164⟩,⟨(R Z2219 u108 108),(R Z6040 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7070,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨(R u91 Z1379 91),(R Z5135 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2417,Z6662,Z2417,Z2417⟩,⟨Z3234,(R (R Z7537 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨Z1531,Z5361,Z1531,Z1531⟩,⟨Z2678,(R (R (R Z6797 u4 4) u35 35) u99 99),Z2678,Z2678⟩,Z3388⟩,⟨⟨(R u91 Z979 91),(R (R Z4775 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z5678,Z1658,Z1658⟩,⟨Z2859,(R Z6926 u6 6),Z2859,Z2859⟩,Z3632⟩⟩,⟨⟨⟨Z300,(R (R Z4026 u8 8) u72 72),Z300,Z300⟩,⟨Z1202,Z4957,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6090 u6 6),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z3112 57),(R Z7225 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R u27 Z1397 27),(R Z5184 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2445,(R (R Z6720 u4 4) u6 6),Z2445,Z2445⟩,⟨Z3271,(R (R Z7654 u35 35) u99 99),Z3271,Z3271⟩⟩,⟨⟨(R Z803 u8 8),Z4638,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),Z5455,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),(R Z6824 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3465⟩,⟨⟨Z1028,(R (R Z4806 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1898 101),Z5746,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2898,(R (R Z6946 u6 6) u85 85),Z2898,Z2898⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,(R (R Z4847 u8 8) u72 72),Z1100,Z1100⟩,⟨(R u101 Z2000 101),Z5816,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),(R Z6977 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨Z1245,(R Z5082 u78 78),Z1245,Z1245⟩,⟨Z2329,(R Z6350 u85 85),Z2329,Z2329⟩,⟨Z3182,Z7338,Z3182,Z3182⟩⟩,⟨⟨Z690,Z4412,Z690,Z690⟩,⟨Z1469,Z5224,Z1469,Z1469⟩,⟨(R u121 Z2529 121),(R (R (R Z6755 u4 4) u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3297,(R (R Z7790 u35 35) u99 99),Z3297,Z3297⟩⟩,⟨⟨Z906,Z4722,Z906,Z906⟩,⟨Z1622,Z5510,Z1622,Z1622⟩,⟨Z2793,(R Z6875 u4 4),Z2793,Z2793⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R Z4876 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u44 Z2130 44),(R Z5984 u4 4),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2973 121),(R (R Z7023 u6 6) u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4164 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,(R Z5103 u78 78),Z1347,Z1347⟩,⟨(R Z2380 u78 78),(R Z6478 u52 52),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3202,(R Z7475 u52 52),Z3202,Z3202⟩⟩,⟨⟨Z761,Z4512,Z761,Z761⟩,⟨Z1508,Z5318,Z1508,Z1508⟩,⟨(R Z2593 u98 98),(R Z6777 u4 4),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3314⟩,⟨⟨Z934,(R (R (R Z4759 u8 8) u72 72) u78 78),Z934,Z934⟩,⟨Z1646,Z5578,Z1646,Z1646⟩,⟨Z2836,(R (R (R Z6908 u6 6) u35 35) u99 99),Z2836,Z2836⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z3998 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1181,(R (R Z4902 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6050 u6 6) u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7112,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z593,Z4242,Z593,Z593⟩,⟨(R u91 Z1383 91),(R Z5158 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,Z6688,Z2429,Z2429⟩,⟨Z3258,(R Z7573 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z781,Z4596,Z781,Z781⟩,⟨Z1539,Z5385,Z1539,Z1539⟩,⟨Z2686,(R Z6804 u4 4),Z2686,Z2686⟩,Z3415⟩,⟨⟨Z989,(R (R Z4781 u8 8) u72 72),Z989,Z989⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5702,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2874,(R Z6930 u6 6),Z2874,Z2874⟩,Z3661⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4036 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1208,Z4975,Z1208,Z1208⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6106,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z3137 121),(R (R Z7259 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z642,Z4320,Z642,Z642⟩,⟨(R u27 Z1401 27),(R Z5189 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2454 44),(R (R (R Z6727 u4 4) u6 6) u52 52),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3275,(R (R Z7658 u35 35) u99 99),Z3275,Z3275⟩⟩,⟨⟨Z822,Z4660,Z822,Z822⟩,⟨(R u27 Z1566 27),Z5476,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),(R Z6833 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3472⟩,⟨⟨Z1033,(R (R Z4811 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1903 101),Z5751,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2903,(R Z6953 u6 6),Z2903,Z2903⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1040,(R (R Z4819 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1939 101),Z5796,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2923 57),(R (R Z6959 u6 6) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4046 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1219,Z5029,Z1219,Z1219⟩,⟨(R u37 Z2285 37),(R Z6154 u52 52),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),Z7281,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z669 u78 78),Z4352,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1423 91),Z5197,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2470 104),(R (R Z6735 u4 4) u85 85),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3280,Z7680,Z3280,Z3280⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4680,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1585 91),Z5481,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,(R (R (R Z6851 u4 4) u35 35) u99 99),Z2768,Z2768⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R (R Z4856 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u104 (R Z2061 u72 72) 104),Z5866,(R u104 (R Z2061 u72 72) 104),(R u104 (R Z2061 u72 72) 104)⟩,⟨(R u121 Z2945 121),(R (R (R Z6983 u6 6) u35 35) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z485,Z4112,Z485,Z485⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5087 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,Z6390,Z2348,Z2348⟩,⟨Z3188,Z7385,Z3188,Z3188⟩⟩,⟨⟨Z731,Z4442,Z731,Z731⟩,⟨(R Z1494 u85 85),Z5281,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2568,(R Z6762 u4 4),Z2568,Z2568⟩,⟨Z3302,(R Z7839 u52 52),Z3302,Z3302⟩⟩,⟨⟨Z918,Z4732,Z918,Z918⟩,⟨Z1630,Z5529,Z1630,Z1630⟩,⟨Z2802,(R Z6881 u4 4),Z2802,Z2802⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3976 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1146 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6014 u4 4) u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7029 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4184 u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1354,(R Z5116 u78 78),Z1354,Z1354⟩,⟨Z2392,(R (R (R Z6586 u35 35) u52 52) u99 99),Z2392,Z2392⟩,⟨Z3207,(R Z7495 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨Z1515,Z5338,Z1515,Z1515⟩,⟨(R Z2641 u99 99),(R Z6782 u4 4),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3326⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,Z5605,Z1651,Z1651⟩,⟨Z2852,(R Z6916 u6 6),Z2852,Z2852⟩,Z3604⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4008 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1195 u85 85),(R Z4910 u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2230 44),(R Z6056 u6 6),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3099 u108 108),Z7182,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z608,Z4258,Z608,Z608⟩,⟨(R u91 Z1389 91),(R Z5171 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2434,Z6708,Z2434,Z2434⟩,⟨Z3264,(R (R (R Z7603 u35 35) u85 85) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z790,Z4612,Z790,Z790⟩,⟨(R Z1549 u78 78),Z5413,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2696 u100 100),(R (R Z6812 u4 4) u85 85),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3445⟩,⟨⟨Z1018,(R (R Z4796 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z5707,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2890,(R Z6935 u6 6),Z2890,Z2890⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3817,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1066,(R (R Z4824 u8 8) u72 72),Z1066,Z1066⟩,⟨(R u37 Z1973 37),Z5808,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),(R (R Z6966 u6 6) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1231,Z5051,Z1231,Z1231⟩,⟨(R u101 Z2310 101),Z6192,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3170,(R (R Z7298 u35 35) u99 99),Z3170,Z3170⟩⟩,⟨⟨Z675,Z4378,Z675,Z675⟩,⟨(R u91 Z1427 91),Z5205,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2477,(R Z6742 u4 4),Z2477,Z2477⟩,⟨Z3284,(R (R Z7702 u35 35) u99 99),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z872 65),Z4700,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1592 91),Z5494,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),(R (R (R Z6855 u4 4) u35 35) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R (R Z4869 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u121 Z2096 121),Z5871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),(R (R (R Z7003 u6 6) u35 35) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4124 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5095 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),(R (R Z6434 u52 52) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3195,(R Z7422 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z747,Z4468,Z747,Z747⟩,⟨(R Z1499 u85 85),Z5292,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2582,(R Z6767 u4 4),Z2582,Z2582⟩,Z3306⟩,⟨⟨Z926,(R (R Z4737 u8 8) u72 72),Z926,Z926⟩,⟨Z1635,Z5540,Z1635,Z1635⟩,⟨Z2806,(R (R (R Z6892 u6 6) u35 35) u99 99),Z2806,Z2806⟩,Z3574⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z3984 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1154,(R (R Z4893 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z2168 u98 98),(R Z6026 u4 4),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),(R Z7035 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4204,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,(R Z5131 u78 78),Z1358,Z1358⟩,⟨Z2412,(R (R Z6600 u35 35) u99 99),Z2412,Z2412⟩,⟨Z3211,(R (R Z7533 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z773,Z4542,Z773,Z773⟩,⟨Z1526,Z5352,Z1526,Z1526⟩,⟨Z2674,(R (R Z6793 u4 4) u85 85),Z2674,Z2674⟩,Z3382⟩,⟨⟨(R u91 Z971 91),(R (R Z4769 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z5672,Z1655,Z1655⟩,⟨Z2856,(R Z6920 u6 6),Z2856,Z2856⟩,Z3616⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4020 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1199,(R Z4918 u78 78),Z1199,Z1199⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6080 u6 6),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R Z3103 u108 108),Z7201,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),Z4292,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),(R Z5177 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,(R (R Z6717 u4 4) u6 6),Z2439,Z2439⟩,⟨Z3268,(R (R Z7634 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨(R Z799 u8 8),Z4622,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u37 Z2703 37),(R (R Z6816 u4 4) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3456⟩,⟨⟨Z1025,(R (R Z4802 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1895 101),Z5723,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u104 Z2895 104),(R Z6943 u6 6),(R u104 Z2895 104),(R u104 Z2895 104)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R (R Z4842 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5813,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2937 121),(R Z6971 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨Z1238,(R Z5073 u78 78),Z1238,Z1238⟩,⟨(R u101 Z2317 101),Z6274,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3178,(R Z7330 u85 85),Z3178,Z3178⟩⟩,⟨⟨Z683,Z4400,Z683,Z683⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z6751 u4 4) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,(R (R (R Z7783 u35 35) u52 52) u99 99),Z3294,Z3294⟩⟩,⟨⟨Z896,Z4714,Z896,Z896⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨Z2788,(R Z6872 u4 4),Z2788,Z2788⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R (R Z4873 u8 8) u72 72),Z1138,Z1138⟩,⟨Z2112,(R Z5974 u4 4),Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R (R (R Z7007 u6 6) u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4156 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1330,(R Z5100 u78 78),Z1330,Z1330⟩,⟨(R Z2377 u78 78),Z6452,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3199,(R Z7440 u52 52),Z3199,Z3199⟩⟩,⟨⟨Z758,Z4504,Z758,Z758⟩,⟨Z1504,Z5307,Z1504,Z1504⟩,⟨(R Z2590 u98 98),(R Z6774 u4 4),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3310⟩,⟨⟨Z931,(R (R (R Z4753 u8 8) u72 72) u78 78),Z931,Z931⟩,⟨Z1642,Z5568,Z1642,Z1642⟩,⟨Z2824,(R Z6903 u6 6),Z2824,Z2824⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3992 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1169,(R (R Z4899 u8 8) u72 72),Z1169,Z1169⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6044 u6 6),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7090,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 Z578 44),Z4222,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1380 91),(R Z5136 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,Z6664,Z2418,Z2418⟩,⟨Z3245,Z7554,Z3245,Z3245⟩⟩,⟨⟨Z777,Z4550,Z777,Z777⟩,⟨Z1533,Z5370,Z1533,Z1533⟩,⟨Z2680,(R Z6800 u4 4),Z2680,Z2680⟩,Z3390⟩,⟨⟨(R u91 Z980 91),(R (R Z4776 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5679,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2861,(R Z6927 u6 6),Z2861,Z2861⟩,Z3635⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4028 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,Z4968,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6092 u6 6),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z3118 57),Z7227,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z5185 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R (R (R (R Z6722 u4 4) u6 6) u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3272,(R (R Z7655 u35 35) u99 99),Z3272,Z3272⟩⟩,⟨⟨Z809,Z4640,Z809,Z809⟩,⟨(R u27 Z1560 27),Z5458,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),(R Z6826 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3469⟩,⟨⟨Z1029,(R (R Z4807 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5747,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2899 104),(R Z6947 u6 6),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R (R Z4848 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u104 Z2051 104),Z5820,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u121 Z2941 121),(R (R Z6978 u6 6) u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,⟨(R Z1250 u72 72),(R Z5083 u78 78),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2339,Z6354,Z2339,Z2339⟩,⟨Z3183,Z7347,Z3183,Z3183⟩⟩,⟨⟨Z694,Z4416,Z694,Z694⟩,⟨Z1470,Z5231,Z1470,Z1470⟩,⟨Z2537,(R Z6758 u4 4),Z2537,Z2537⟩,⟨Z3298,(R (R (R Z7791 u35 35) u52 52) u99 99),Z3298,Z3298⟩⟩,⟨⟨Z908,Z4724,Z908,Z908⟩,⟨Z1626,Z5512,Z1626,Z1626⟩,⟨Z2794,(R Z6876 u4 4),Z2794,Z2794⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z5986 u4 4),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2974 121),(R Z7024 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4168 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1350,(R Z5106 u78 78),Z1350,Z1350⟩,⟨(R Z2381 u78 78),Z6482,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3203,Z7476,Z3203,Z3203⟩⟩,⟨⟨Z763,Z4520,Z763,Z763⟩,⟨Z1509,Z5327,Z1509,Z1509⟩,⟨Z2594,(R Z6778 u4 4),Z2594,Z2594⟩,Z3315⟩,⟨⟨Z935,(R (R (R Z4760 u8 8) u72 72) u78 78),Z935,Z935⟩,⟨Z1647,Z5579,Z1647,Z1647⟩,⟨Z2837,(R Z6911 u6 6),Z2837,Z2837⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4000 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1183,(R (R Z4903 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R (R Z6052 u6 6) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7113,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z596,Z4244,Z596,Z596⟩,⟨(R u91 Z1384 91),(R Z5161 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,(R Z6690 u52 52),Z2430,Z2430⟩,⟨Z3259,(R (R Z7574 u52 52) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z783,Z4600,Z783,Z783⟩,⟨Z1541,Z5386,Z1541,Z1541⟩,⟨Z2688,(R Z6805 u4 4),Z2688,Z2688⟩,Z3417⟩,⟨⟨(R Z1011 u52 52),(R (R Z4782 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1885 37),Z5703,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2881 u52 52),(R Z6931 u6 6),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨Z326,(R (R Z4038 u8 8) u72 72),Z326,Z326⟩,⟨Z1210,Z5005,Z1210,Z1210⟩,⟨(R u44 Z2242 44),(R Z6118 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3138 121),(R (R Z7260 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z643,Z4326,Z643,Z643⟩,⟨(R u27 Z1403 27),(R Z5190 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2463 104),(R (R Z6728 u4 4) u6 6),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3276,(R (R Z7659 u35 35) u99 99),Z3276,Z3276⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4662,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1571 27),Z5477,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2748 u85 85),(R Z6834 u4 4),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3491⟩,⟨⟨Z1034,(R (R Z4812 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1904 101),Z5752,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u104 Z2904 104),(R Z6954 u6 6),(R u104 Z2904 104),(R u104 Z2904 104)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,(R (R Z4820 u8 8) u72 72),Z1044,Z1044⟩,⟨(R u101 Z1940 101),Z5799,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2930 121),(R (R Z6960 u6 6) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4048 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1225 u8 8),Z5032,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2291 37),Z6162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),Z7285,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z670,Z4354,Z670,Z670⟩,⟨(R u91 Z1424 91),Z5199,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2471,(R Z6736 u4 4),Z2471,Z2471⟩,⟨Z3281,(R Z7683 u52 52),Z3281,Z3281⟩⟩,⟨⟨(R u1 Z836 1),Z4684,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1586 91),Z5487,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),Z2771,Z2771⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z4857 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u104 (R (R Z2062 u72 72) u100 100) 104),Z5868,(R u104 (R (R Z2062 u72 72) u100 100) 104),(R u104 (R (R Z2062 u72 72) u100 100) 104)⟩,⟨Z2946,(R Z6986 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5088 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),(R Z6402 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,Z7390,Z3192,Z3192⟩⟩,⟨⟨Z733,Z4448,Z733,Z733⟩,⟨(R Z1495 u85 85),Z5282,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2571,(R Z6763 u4 4),Z2571,Z2571⟩,Z3303⟩,⟨⟨Z920,(R (R (R Z4733 u8 8) u72 72) u78 78),Z920,Z920⟩,⟨Z1631,Z5530,Z1631,Z1631⟩,⟨Z2803,(R Z6882 u4 4),Z2803,Z2803⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4889 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6016 u4 4) u52 52),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7031 u6 6) u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4194,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,(R Z5125 u78 78),Z1355,Z1355⟩,⟨Z2401,(R (R (R Z6588 u35 35) u52 52) u99 99),Z2401,Z2401⟩,⟨Z3208,(R (R Z7503 u35 35) u99 99),Z3208,Z3208⟩⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨Z1516,Z5340,Z1516,Z1516⟩,⟨Z2642,(R (R (R Z6784 u4 4) u35 35) u99 99),Z2642,Z2642⟩,Z3337⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,Z5607,Z1652,Z1652⟩,⟨Z2853,(R Z6917 u6 6),Z2853,Z2853⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4014 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u85 85),(R Z4912 u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6060 u6 6),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z3100,Z7190,Z3100,Z3100⟩⟩,⟨⟨Z612,Z4270,Z612,Z612⟩,⟨(R u91 Z1390 91),(R Z5174 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R (R Z6713 u4 4) u6 6),Z2435,Z2435⟩,⟨Z3265,(R Z7620 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z793,Z4614,Z793,Z793⟩,⟨(R Z1550 u78 78),Z5415,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2697 u100 100),(R (R Z6813 u4 4) u85 85),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3446⟩,⟨⟨Z1019,(R (R Z4797 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1892 101),Z5718,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u104 Z2891 104),(R (R (R Z6937 u6 6) u35 35) u99 99),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R (R Z4829 u8 8) u72 72),Z1067,Z1067⟩,⟨(R u37 Z1974 37),Z5809,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),(R (R (R Z6967 u6 6) u52 52) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,(R Z5065 u78 78),Z1232,Z1232⟩,⟨(R u101 Z2311 101),Z6210,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3172,(R Z7303 u52 52),Z3172,Z3172⟩⟩,⟨⟨Z677,Z4380,Z677,Z677⟩,⟨(R u91 Z1428 91),Z5208,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2481 104),(R Z6745 u4 4),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3291,(R (R Z7703 u35 35) u99 99),Z3291,Z3291⟩⟩,⟨⟨(R Z878 u85 85),Z4704,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1596 91),Z5496,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),(R Z6869 u4 4),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,(R (R Z4870 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u121 Z2100 121),Z5872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z7004 u6 6) u35 35) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4132 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R Z5096 u78 78),Z1307,Z1307⟩,⟨(R Z2355 u38 38),(R Z6438 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3196,Z7429,Z3196,Z3196⟩⟩,⟨⟨Z749,Z4470,Z749,Z749⟩,⟨Z1500,Z5294,Z1500,Z1500⟩,⟨Z2585,(R Z6768 u4 4),Z2585,Z2585⟩,Z3307⟩,⟨⟨Z927,(R (R Z4740 u8 8) u72 72),Z927,Z927⟩,⟨Z1636,Z5552,Z1636,Z1636⟩,⟨Z2811,(R Z6895 u6 6),Z2811,Z2811⟩,Z3575⟩⟩,⟨⟨⟨Z175,(R (R Z3986 u8 8) u72 72),Z175,Z175⟩,⟨Z1158,(R (R Z4895 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6030 u6 6),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7039,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4206,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R Z5132 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z6654,Z2414,Z2414⟩,⟨Z3219,(R (R Z7534 u35 35) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z774,Z4544,Z774,Z774⟩,⟨Z1527,Z5354,Z1527,Z1527⟩,⟨Z2675,(R Z6794 u4 4),Z2675,Z2675⟩,Z3384⟩,⟨⟨(R u91 Z973 91),(R (R Z4770 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z5676,Z1656,Z1656⟩,⟨Z2857,(R Z6921 u6 6),Z2857,Z2857⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4022 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1200 u85 85),Z4933,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2235 44),(R Z6084 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3105,Z7210,Z3105,Z3105⟩⟩,⟨⟨(R Z616 u108 108),Z4298,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1395 27),(R Z5179 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2441 44),(R (R (R Z6718 u4 4) u6 6) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3269,Z7637,Z3269,Z3269⟩⟩,⟨⟨(R Z801 u8 8),Z4628,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z5427,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2710 37),(R (R (R Z6820 u4 4) u35 35) u99 99),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3458⟩,⟨⟨Z1026,(R (R Z4804 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z5724,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2896,(R Z6944 u6 6),Z2896,Z2896⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1097,(R (R Z4845 u8 8) u72 72),Z1097,Z1097⟩,⟨(R u101 Z1998 101),Z5814,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z6973 u6 6) u35 35) u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,⟨Z1240,(R Z5076 u78 78),Z1240,Z1240⟩,⟨(R u101 Z2320 101),Z6276,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3180,Z7332,Z3180,Z3180⟩⟩,⟨⟨Z684,Z4404,Z684,Z684⟩,⟨Z1455,Z5215,Z1455,Z1455⟩,⟨(R u121 Z2519 121),(R Z6752 u4 4),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3295,(R (R Z7785 u35 35) u99 99),Z3295,Z3295⟩⟩,⟨⟨Z898,Z4716,Z898,Z898⟩,⟨Z1620,Z5508,Z1620,Z1620⟩,⟨Z2790,(R Z6873 u4 4),Z2790,Z2790⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R (R Z4874 u8 8) u72 72),Z1139,Z1139⟩,⟨Z2117,(R Z5976 u4 4),Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R (R (R Z7008 u6 6) u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4160 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1344,(R Z5101 u78 78),Z1344,Z1344⟩,⟨(R Z2378 u78 78),(R (R Z6458 u35 35) u99 99),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3200,(R (R (R Z7457 u35 35) u52 52) u99 99),Z3200,Z3200⟩⟩,⟨⟨Z759,Z4506,Z759,Z759⟩,⟨Z1506,Z5308,Z1506,Z1506⟩,⟨(R Z2591 u98 98),(R (R Z6775 u4 4) u52 52),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3312⟩,⟨⟨Z932,(R (R (R Z4754 u8 8) u72 72) u78 78),Z932,Z932⟩,⟨Z1643,Z5574,Z1643,Z1643⟩,⟨Z2830,(R Z6905 u6 6),Z2830,Z2830⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z3994 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1170,(R (R Z4900 u8 8) u72 72),Z1170,Z1170⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6046 u6 6),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7101 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4226,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),(R Z5141 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,(R Z6676 u52 52),Z2424,Z2424⟩,⟨Z3247,(R (R (R Z7569 u35 35) u85 85) u99 99),Z3247,Z3247⟩⟩,⟨⟨Z778,Z4592,Z778,Z778⟩,⟨Z1535,Z5371,Z1535,Z1535⟩,⟨Z2682,(R Z6801 u4 4),Z2682,Z2682⟩,Z3412⟩,⟨⟨(R u91 Z982 91),(R (R Z4777 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5699,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2863,(R (R Z6928 u6 6) u52 52),Z2863,Z2863⟩,Z3637⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4032 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1205,Z4970,Z1205,Z1205⟩,⟨(R u44 Z2239 44),(R Z6094 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3132 121),Z7232,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z639,Z4314,Z639,Z639⟩,⟨(R u27 Z1399 27),(R Z5187 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),(R (R Z6725 u4 4) u6 6),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3273,(R (R (R Z7656 u35 35) u52 52) u99 99),Z3273,Z3273⟩⟩,⟨⟨Z810,Z4644,Z810,Z810⟩,⟨(R u27 Z1564 27),Z5473,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),(R Z6827 u4 4),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3470⟩,⟨⟨Z1031,(R (R Z4809 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1901 101),Z5748,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2901 104),(R Z6948 u6 6),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R (R Z4850 u8 8) u72 72),Z1104,Z1104⟩,⟨(R u104 (R Z2058 u100 100) 104),Z5832,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u121 Z2942 121),(R Z6979 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z481,Z4094,Z481,Z481⟩,⟨(R Z1252 u72 72),(R Z5084 u78 78),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2341,(R (R Z6366 u35 35) u99 99),Z2341,Z2341⟩,⟨Z3184,(R Z7349 u52 52),Z3184,Z3184⟩⟩,⟨⟨Z724,Z4420,Z724,Z724⟩,⟨Z1473,Z5233,Z1473,Z1473⟩,⟨Z2541,(R Z6759 u4 4),Z2541,Z2541⟩,⟨Z3299,(R (R (R Z7792 u35 35) u52 52) u99 99),Z3299,Z3299⟩⟩,⟨⟨Z910,Z4726,Z910,Z910⟩,⟨Z1627,Z5518,Z1627,Z1627⟩,⟨Z2797,(R Z6877 u4 4),Z2797,Z2797⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u34 Z2135 34),(R Z5988 u4 4),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2975 121),(R Z7025 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4176 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,(R Z5109 u78 78),Z1351,Z1351⟩,⟨Z2382,Z6484,Z2382,Z2382⟩,⟨Z3204,Z7478,Z3204,Z3204⟩⟩,⟨⟨Z764,Z4522,Z764,Z764⟩,⟨Z1510,Z5329,Z1510,Z1510⟩,⟨(R Z2616 u52 52),(R Z6779 u4 4),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3316⟩,⟨⟨Z936,(R (R (R Z4761 u8 8) u72 72) u78 78),Z936,Z936⟩,⟨Z1648,Z5582,Z1648,Z1648⟩,⟨Z2840,(R (R Z6913 u6 6) u52 52),Z2840,Z2840⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4002 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,(R Z4904 u78 78),Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R Z6053 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3052,(R Z7114 u52 52),Z3052,Z3052⟩⟩,⟨⟨Z602,Z4246,Z602,Z602⟩,⟨(R u91 Z1385 91),(R Z5162 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2431,(R Z6694 u52 52),Z2431,Z2431⟩,⟨Z3260,(R Z7575 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z784,Z4604,Z784,Z784⟩,⟨Z1544,Z5387,Z1544,Z1544⟩,⟨Z2691,(R (R Z6806 u4 4) u85 85),Z2691,Z2691⟩,Z3437⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R (R Z4783 u8 8) u72 72),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5704,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2887,(R Z6932 u6 6),Z2887,Z2887⟩,Z3665⟩⟩,⟨⟨⟨Z345,(R (R Z4040 u8 8) u72 72),Z345,Z345⟩,⟨Z1212,Z5021,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6126,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z3142 121),(R (R (R Z7261 u35 35) u52 52) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4336,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1404 27),(R Z5191 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2464,(R (R Z6729 u4 4) u6 6),Z2464,Z2464⟩,⟨Z3277,Z7673,Z3277,Z3277⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4664,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),Z5478,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,(R (R Z6835 u4 4) u52 52),Z2753,Z2753⟩,Z3495⟩,⟨⟨Z1035,(R (R Z4814 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5789,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u104 Z2905 104),(R (R Z6955 u6 6) u52 52),(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3814,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1063,(R (R Z4822 u8 8) u72 72),Z1063,Z1063⟩,⟨(R u101 Z1941 101),Z5804,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R (R (R (R Z6962 u6 6) u35 35) u85 85) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,Z5033,Z1228,Z1228⟩,⟨(R u101 Z2304 101),Z6176,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,Z7290,Z3155,Z3155⟩⟩,⟨⟨Z672,Z4366,Z672,Z672⟩,⟨(R u91 Z1425 91),Z5201,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2475 104),(R Z6737 u4 4),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3282,(R (R Z7700 u35 35) u99 99),Z3282,Z3282⟩⟩,⟨⟨(R u65 Z859 65),Z4688,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z5492,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),(R (R (R Z6853 u4 4) u35 35) u99 99),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z4858 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u104 (R (R Z2063 u72 72) u100 100) 104),Z5869,(R u104 (R (R Z2063 u72 72) u100 100) 104),(R u104 (R (R Z2063 u72 72) u100 100) 104)⟩,⟨(R u57 Z2947 57),(R (R Z6988 u6 6) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5090 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),(R (R (R Z6414 u35 35) u85 85) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3193,Z7410,Z3193,Z3193⟩⟩,⟨⟨Z737,Z4456,Z737,Z737⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨Z2574,(R Z6765 u4 4),Z2574,Z2574⟩,Z3304⟩,⟨⟨Z921,(R (R Z4734 u8 8) u72 72),Z921,Z921⟩,⟨Z1632,Z5536,Z1632,Z1632⟩,⟨Z2804,(R Z6883 u4 4),Z2804,Z2804⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z4891 u8 8) u72 72),Z1151,Z1151⟩,⟨(R Z2166 u108 108),(R Z6018 u4 4),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7032 u6 6) u52 52),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4198,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1356,(R Z5127 u78 78),Z1356,Z1356⟩,⟨Z2406,(R (R Z6590 u35 35) u99 99),Z2406,Z2406⟩,⟨Z3209,Z7506,Z3209,Z3209⟩⟩,⟨⟨Z771,Z4538,Z771,Z771⟩,⟨Z1520,Z5341,Z1520,Z1520⟩,⟨(R Z2644 u99 99),(R Z6787 u4 4),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3339⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,Z5660,Z1653,Z1653⟩,⟨Z2854,(R Z6918 u6 6),Z2854,Z2854⟩,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4016 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1197 u85 85),(R Z4913 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z6066 u6 6) u35 35) u99 99),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z3101 u108 108),(R (R Z7193 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4272,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1391 91),(R Z5175 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),(R (R Z6714 u4 4) u6 6),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3266,(R Z7621 u85 85),Z3266,Z3266⟩⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨(R Z1551 u78 78),Z5416,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2698 u100 100),(R (R (R Z6814 u4 4) u52 52) u85 85),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3447⟩,⟨⟨Z1021,(R (R Z4799 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1893 101),Z5721,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2892,(R Z6940 u6 6),Z2892,Z2892⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1068,(R (R Z4838 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5811,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2935 121),(R (R Z6968 u6 6) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,⟨Z1234,(R Z5066 u78 78),Z1234,Z1234⟩,⟨(R u101 Z2313 101),Z6232,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3173,Z7304,Z3173,Z3173⟩⟩,⟨⟨Z678,Z4388,Z678,Z678⟩,⟨(R u91 Z1429 91),Z5211,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2484 u108 108),(R Z6748 u4 4),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3292,(R (R Z7704 u35 35) u99 99),Z3292,Z3292⟩⟩,⟨⟨Z883,Z4710,Z883,Z883⟩,⟨(R u91 Z1597 91),Z5498,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),(R (R Z6870 u4 4) u52 52),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3876,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1136,(R (R Z4871 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u121 Z2102 121),(R (R Z5954 u4 4) u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7005 u6 6) u35 35) u52 52) u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4134 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,(R Z5098 u78 78),Z1324,Z1324⟩,⟨Z2367,(R Z6442 u85 85),Z2367,Z2367⟩,⟨Z3197,Z7431,Z3197,Z3197⟩⟩,⟨⟨Z752,Z4486,Z752,Z752⟩,⟨Z1501,Z5300,Z1501,Z1501⟩,⟨(R Z2588 u98 98),(R (R (R Z6770 u4 4) u35 35) u99 99),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3308⟩,⟨⟨Z929,(R (R Z4742 u8 8) u72 72),Z929,Z929⟩,⟨Z1640,Z5555,Z1640,Z1640⟩,⟨Z2813,(R Z6901 u6 6),Z2813,Z2813⟩,Z3578⟩⟩,⟨⟨⟨Z181,(R (R Z3988 u8 8) u72 72),Z181,Z181⟩,⟨Z1160,(R (R Z4896 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6038 u6 6),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7056,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z560,Z4210,Z560,Z560⟩,⟨(R u91 Z1378 91),(R Z5134 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z6656,Z2415,Z2415⟩,⟨Z3233,(R (R (R Z7535 u35 35) u52 52) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z775,Z4546,Z775,Z775⟩,⟨Z1528,Z5360,Z1528,Z1528⟩,⟨Z2677,(R Z6795 u4 4),Z2677,Z2677⟩,Z3386⟩,⟨⟨(R u91 Z977 91),(R (R Z4772 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z5677,Z1657,Z1657⟩,⟨Z2858,(R (R (R Z6923 u6 6) u35 35) u99 99),Z2858,Z2858⟩,Z3620⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4024 u8 8) u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1201,Z4952,Z1201,Z1201⟩,⟨(R u44 Z2236 44),(R (R Z6086 u6 6) u52 52),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3106 57),(R Z7222 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4304,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1396 27),(R Z5181 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2442 44),(R (R Z6719 u4 4) u6 6),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3270,Z7638,Z3270,Z3270⟩⟩,⟨⟨(R Z802 u8 8),Z4636,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),Z5445,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2716 37),(R Z6823 u4 4),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3460⟩,⟨⟨Z1027,(R (R Z4805 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1897 101),Z5735,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u104 Z2897 104),(R Z6945 u6 6),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,(R (R Z4846 u8 8) u72 72),Z1099,Z1099⟩,⟨(R u101 Z1999 101),Z5815,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),(R Z6976 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,⟨Z1242,(R Z5079 u78 78),Z1242,Z1242⟩,⟨(R u101 Z2322 101),Z6304,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,Z7337,Z3181,Z3181⟩⟩,⟨⟨Z687,Z4406,Z687,Z687⟩,⟨Z1468,Z5221,Z1468,Z1468⟩,⟨(R u121 Z2523 121),(R Z6753 u4 4),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3296,(R (R (R Z7787 u35 35) u52 52) u99 99),Z3296,Z3296⟩⟩,⟨⟨Z901,Z4720,Z901,Z901⟩,⟨Z1621,Z5509,Z1621,Z1621⟩,⟨Z2792,(R (R Z6874 u4 4) u52 52),Z2792,Z2792⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R (R Z4875 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z5978 u4 4) u85 85),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2956 57),(R Z7022 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z512,(R Z4162 u78 78),Z512,Z512⟩,⟨Z1345,(R Z5102 u78 78),Z1345,Z1345⟩,⟨(R Z2379 u78 78),Z6472,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3201,(R (R Z7459 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z760,Z4508,Z760,Z760⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨(R Z2592 u98 98),(R Z6776 u4 4),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3313⟩,⟨⟨Z933,(R (R (R Z4757 u8 8) u72 72) u78 78),Z933,Z933⟩,⟨Z1644,Z5576,Z1644,Z1644⟩,⟨Z2834,(R Z6906 u6 6),Z2834,Z2834⟩,Z3593⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z3996 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1180,(R (R Z4901 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2224 44),(R Z6048 u6 6),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7107,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z592,Z4238,Z592,Z592⟩,⟨(R u91 Z1382 91),(R Z5146 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6684,Z2427,Z2427⟩,⟨Z3257,(R Z7572 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z780,Z4594,Z780,Z780⟩,⟨Z1537,Z5372,Z1537,Z1537⟩,⟨Z2684,(R Z6803 u4 4),Z2684,Z2684⟩,Z3413⟩,⟨⟨Z985,(R (R Z4780 u8 8) u72 72),Z985,Z985⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5700,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2868,(R Z6929 u6 6),Z2868,Z2868⟩,Z3639⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4034 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1206,Z4972,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6100 u6 6),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z3136 121),Z7233,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z640,Z4316,Z640,Z640⟩,⟨(R u27 Z1400 27),(R Z5188 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R (R Z6726 u4 4) u6 6),Z2451,Z2451⟩,⟨Z3274,(R (R Z7657 u35 35) u99 99),Z3274,Z3274⟩⟩,⟨⟨Z813,Z4648,Z813,Z813⟩,⟨(R u27 Z1565 27),Z5474,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),(R (R (R Z6830 u4 4) u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3471⟩,⟨⟨Z1032,(R (R Z4810 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1902 101),Z5750,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u104 Z2902 104),(R (R (R Z6950 u6 6) u35 35) u99 99),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R (R Z4852 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u104 (R (R Z2059 u72 72) u100 100) 104),Z5837,(R u104 (R (R Z2059 u72 72) u100 100) 104),(R u104 (R (R Z2059 u72 72) u100 100) 104)⟩,⟨(R u121 Z2943 121),(R Z6980 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z482,Z4100,Z482,Z482⟩,⟨(R Z1253 u72 72),(R Z5085 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2342,(R (R Z6368 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3186,(R (R Z7368 u35 35) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z726,Z4436,Z726,Z726⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨(R u34 Z2560 34),(R (R Z6760 u4 4) u52 52),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3300,(R (R Z7794 u35 35) u99 99),Z3300,Z3300⟩⟩,⟨⟨Z911,Z4728,Z911,Z911⟩,⟨Z1628,Z5519,Z1628,Z1628⟩,⟨Z2800,(R (R Z6878 u4 4) u52 52),Z2800,Z2800⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R Z1144 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2150,(R (R (R Z5994 u4 4) u35 35) u99 99),Z2150,Z2150⟩,⟨(R u121 Z2976 121),(R Z7026 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4178 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1352,(R Z5113 u78 78),Z1352,Z1352⟩,⟨Z2388,Z6488,Z2388,Z2388⟩,⟨Z3205,(R Z7485 u52 52),Z3205,Z3205⟩⟩,⟨⟨Z765,Z4524,Z765,Z765⟩,⟨Z1511,Z5331,Z1511,Z1511⟩,⟨Z2621,(R (R Z6780 u4 4) u85 85),Z2621,Z2621⟩,Z3321⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,Z5584,Z1649,Z1649⟩,⟨Z2841,(R Z6914 u6 6),Z2841,Z2841⟩,Z3598⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4004 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1193,(R Z4907 u78 78),Z1193,Z1193⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6054 u6 6),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R Z3074 u52 52),(R (R Z7139 u35 35) u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z603,Z4250,Z603,Z603⟩,⟨(R u91 Z1387 91),(R Z5163 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2432,(R Z6696 u52 52),Z2432,Z2432⟩,⟨Z3262,(R Z7576 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z787,Z4608,Z787,Z787⟩,⟨(R Z1547 u78 78),Z5388,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2694 u100 100),(R (R Z6807 u4 4) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3441⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z4784 u8 8) u72 72),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1889 101),Z5705,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u104 Z2888 104),(R (R Z6933 u6 6) u85 85),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3666⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z4042 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1214,Z5022,Z1214,Z1214⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨(R u121 Z3143 121),(R (R Z7263 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4342,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1421 91),(R Z5192 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,(R (R Z6730 u4 4) u6 6),Z2465,Z2465⟩,⟨Z3278,Z7675,Z3278,Z3278⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4668,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1580 91),Z5479,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,(R Z6837 u4 4),Z2764,Z2764⟩,Z3508⟩,⟨⟨Z1036,(R (R Z4815 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5792,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2907,(R Z6956 u6 6),Z2907,Z2907⟩,Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23039 ok23039)
