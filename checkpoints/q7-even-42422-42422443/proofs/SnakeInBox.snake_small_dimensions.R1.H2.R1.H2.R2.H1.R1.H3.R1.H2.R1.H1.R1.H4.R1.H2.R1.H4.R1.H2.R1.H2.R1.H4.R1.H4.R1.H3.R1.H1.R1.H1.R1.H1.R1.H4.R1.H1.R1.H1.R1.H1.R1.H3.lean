import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s21799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 9150621013826612281444) (lf 57727649128485) (lf 57727649128485)) (lf 131956429430988) (lf 132507192074417)) (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8707754992490189996044) (lf 1450033) (lf 1450033)) (lf 12839366271999406669852) (lf 14020088513050675216444)) (node (node (lf 88520954929301) (lf 131955623329876) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 120958896275516) (lf 1531963) (lf 1531963)) (lf 134706081112293) (lf 3211535)) (node (node (lf 10625756967207516225564) (lf 8264979100320919928860) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953559217) (lf 8781587024572645507120) (lf 12953559217) (lf 12953559217)) (lf 15906726115) (lf 3539301))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 8560081958509419560968) (lf 101716168319113) (lf 101716168319113)) (lf 134154714497172) (lf 1666398940121808978)) (node (node (lf 96217938911367) (lf 131951999451166) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607913) (lf 122055320911886) (lf 132504104607913) (lf 132504104607913)) (lf 69825364451359) (lf 1720444884831944766)) (node (node (lf 51129505521685) (lf 7822131139562495524888) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311901) (lf 130855843250256) (lf 68723839311901) (lf 68723839311901)) (lf 128108608413863) (lf 3309861)) (node (node (lf 1008911880453062808) (lf 9150611967044938924060) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126457193447558) (lf 127556637229126) (lf 126457193447558) (lf 126457193447558)) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 9463472261) (lf 1117009268907638868) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 6936642381429482881036) (lf 97318390243469) (lf 97318390243469)) (lf 5839167513) (lf 7852564565)) (node (node (lf 117108257235091) (lf 12081004596) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8117288049742616723476) (lf 134702322458773) (lf 134702322458773)) (lf 6510338141) (lf 17114800321)) (node (node (lf 121506572181645) (lf 7822131141761518780444) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592315) (lf 122056528871456) (lf 4362592315) (lf 4362592315)) (lf 8121032807) (lf 3473717)) (node (node (lf 99517413499043) (lf 8855464068462118993960) (lf 99517413499043) (lf 99517413499043)) (node (lf 1486246157188972610) (lf 130857453863016) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (node (lf 3288719375) (lf 8117288045344570212364) (lf 3288719375) (lf 3288719375)) (lf 6376104027) (lf 2056315)) (node (node (lf 7822230220957885309060) (lf 138550143057966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 8117504222524730900500) (lf 3825639465) (lf 3825639465)) (lf 15101305041) (lf 1144052860462039232)) (node (node (lf 122606218043535) (lf 1116987276057837596) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 122056797306916) (lf 17114325167) (lf 17114325167)) (lf 136904835915945) (lf 3178833)) (node (node (lf 1368103) (lf 1135043457082949752) (lf 1368103) (lf 1368103)) (lf 15906480269) (lf 62129856946257) (lf 12080734260)))) (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (node (lf 89464347790445215167578120) (lf 76974940848136) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 16107962577) (lf 16175177961)) (node (node (lf 17985282052) (lf 126454307012636) (lf 17985282052) (lf 17985282052)) (node (lf 62126769446953) (lf 8560289126291302236172) (lf 62126769446953) (lf 62126769446953)) (lf 139103322218709) (lf 139105067180253)) (node (node (lf 101715631349909) (lf 139652339056726) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451705696443) (lf 1622086) (lf 137451705696443) (lf 137451705696443)) (lf 9003074085041039229092) (lf 3326223)) (node (node (lf 106113677910173) (lf 8265096193911231774748) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953460897) (lf 8781650074967428808752) (lf 12953460897) (lf 12953460897)) (lf 1941613) (lf 3457383))) (node (node (node (lf 1597579) (lf 1116985075893731368) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 108860778528776) (lf 128105521225897) (lf 128105521225897)) (lf 6376054855) (lf 2056419)) (node (node (lf 783713206178758790) (lf 95668786282536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 8191246159524894654478) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 140202833862871) (lf 17114718431)) (node (node (lf 33537050976269) (lf 8855220865286147522584) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 6936714450018637217824) (lf 106115557138605) (lf 106115557138605)) (lf 1071984270166999206) (lf 3162411)) (node (node (lf 811043) (lf 7822176178857304195102) (lf 811043) (lf 811043)) (node (lf 5436399625) (lf 122059750096976) (lf 5436399625) (lf 5436399625)) (lf 9298240007368016167084) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1117015865977405536) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 87970325725196) (lf 130304007577741) (lf 130304007577741)) (lf 712729) (lf 16712114389)) (node (node (lf 86321931657349) (lf 14362706006) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098979476296204436) (lf 8560081965106489327636) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338081) (lf 16980582641)) (node (node (lf 990895282853224596) (lf 7822176177757792567324) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228341791) (lf 8191345248612301635616) (lf 4228341791) (lf 4228341791)) (lf 7584161893) (lf 3473719)) (node (node (lf 125905692598437) (lf 9150666016837537234984) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679499) (lf 8191345275000580702288) (lf 1679499) (lf 1679499)) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 96766418878476) (lf 97318524477583) (lf 97318524477583)) (lf 14967087323) (lf 8523833403)) (node (node (lf 14429659287) (lf 131953475846196) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 1310752) (lf 8120639529) (lf 8120639529)) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 999903581619609750) (lf 8264925057125391384604) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35738221944865) (lf 8117459195324550135844) (lf 35738221944865) (lf 35738221944865)) (lf 136905372803241) (lf 3178845)) (node (node (lf 11342766243) (lf 8412670162993851039802) (lf 11342766243) (lf 11342766243)) (lf 7449747535) (lf 62129856716849) (lf 12886040640)))) (node (node (node (node (lf 548899) (lf 1008913529116033048) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 1114120) (lf 92919941079177) (lf 92919941079177)) (lf 14698569875) (lf 16175177905)) (node (node (lf 918820095354028164) (lf 139648446742556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369155863667154984) (lf 1163278) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 9298167940976811344028) (lf 16980484317)) (node (node (lf 720660063086346376) (lf 126459138850916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026805) (lf 1900648) (lf 35738222026805) (lf 35738222026805)) (lf 1099008067021611172) (lf 3522845)) (node (node (lf 106113677893785) (lf 9371900838335818137628) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 122058407919676) (lf 1630403) (lf 1630403)) (lf 1639378441399517284) (lf 3309933))) (node (node (node (lf 7158066364012550996100) (lf 954858784151855150) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 127552476479496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122060220809414) (lf 2007157)) (node (node (lf 115458788458643) (lf 123156577386536) (lf 115458788458643) (lf 115458788458643)) (node (lf 33538661720085) (lf 87970862596116) (lf 33538661720085) (lf 33538661720085)) (lf 122610245099679) (lf 140203773386943)) (node (node (lf 10478164998020239958036) (lf 8412670144302153367576) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100905971885) (lf 7674638256163890004000) (lf 139100905971885) (lf 139100905971885)) (lf 1908841) (lf 3326251)) (node (node (lf 1351717) (lf 8412724190796216795166) (lf 1351717) (lf 1351717)) (node (lf 860241) (lf 122060555403356) (lf 860241) (lf 860241)) (lf 9298240007367613317292) (lf 3539321))) (node (node (node (lf 1006706695) (lf 1080990367493259366) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 114358605185036) (lf 130304812884109) (lf 130304812884109)) (lf 6510256153) (lf 16980549813)) (node (node (lf 117108257235077) (lf 16107536496) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564857) (lf 108861583835156) (lf 1564857) (lf 1564857)) (lf 53332555735073) (lf 16980517057)) (node (node (lf 1302559) (lf 8855193845887406506012) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 8781650066171335786528) (lf 12953575611) (lf 12953575611)) (lf 7047258153) (lf 3408193)) (node (node (lf 125906229502117) (lf 864793394579767354) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794187) (lf 8781650099156684619868) (lf 1794187) (lf 1794187)) (lf 140203773452463) (lf 13087506460))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221903) (lf 108861046964236) (lf 131403519221903) (lf 131403519221903)) (lf 16846151899) (lf 17114816731)) (node (node (lf 14429708439) (lf 123157785346106) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 129753110380576) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3227913)) (node (node (lf 1318945) (lf 9297942725255005323292) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 103365904662576) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1117020816129425576) (lf 3293533)) (node (node (lf 11745419427) (lf 8412679184486756958292) (lf 11745419427) (lf 11745419427)) (lf 5302181903) (lf 62129454063665) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 94568470110236) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 8560009900915381501960) (lf 128104447402121) (lf 128104447402121)) (lf 134705007206549) (lf 132506789224625)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (node (lf 132504104607919) (lf 103363622961166) (lf 132504104607919) (lf 132504104607919)) (lf 1826911) (lf 139104127525053)) (node (node (lf 828750302635262088) (lf 136355548954736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570860085) (lf 127556637229126) (lf 68723570860085) (lf 68723570860085)) (lf 13208337187768711561254) (lf 3293473)) (node (node (lf 864779649745649816) (lf 9150593952646429409308) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6912925767) (lf 8560181066288524214332) (lf 6912925767) (lf 6912925767)) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1144021520219095098) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 8560226073697495678984) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 999917328870719638) (lf 8121131061)) (node (node (lf 83418980840616371656237074) (lf 136350717116456) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447589) (lf 120956211920916) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621479582) (lf 17114833121)) (node (node (lf 103914654638221) (lf 9150548914451132366872) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 8560136014899087638560) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 57731273498665) (lf 3309873)) (node (node (lf 10773348927598900822020) (lf 7822257249148155150376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 745551) (lf 127558247841886) (lf 745551) (lf 745551)) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025420) (lf 129751768203276) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 991329) (lf 1693419988130267192)) (node (node (lf 7822122132367603810436) (lf 105564793733166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564823) (lf 127553281785876) (lf 1564823) (lf 1564823)) (lf 123710025212065) (lf 16711950529)) (node (node (lf 122606352326807) (lf 864785696924631068) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 8117414159328276348964) (lf 12819325103) (lf 12819325103)) (lf 8121032745) (lf 3162443)) (node (node (lf 8412490009117514285188) (lf 1117015864433901664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513101) (lf 8781713156148537688168) (lf 15906513101) (lf 15906513101)) (lf 1144046262788341934) (lf 13087604776))) (node (node (node (lf 92368171745412) (lf 95667980976156) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071953480082833550) (lf 127552744914956) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 53332555767837) (lf 68727329366109)) (node (node (lf 18143619751945) (lf 123158187999296) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416524441) (lf 1441840) (lf 12416524441) (lf 12416524441)) (lf 107598678076773038304280612) (lf 3260685)) (node (node (lf 35736342732825) (lf 9150395794262824747036) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575601) (lf 122057602613296) (lf 12953575601) (lf 12953575601)) (lf 7449976939) (lf 3318163)) (node (node (lf 15503515783) (lf 8486529211176512684116) (lf 15503515783) (lf 15503515783)) (lf 1712209) (lf 132507192107217) (lf 15302418532))))) (node (node (node (node (node (lf 155653) (lf 16644137080) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 9150666049822886068324) (lf 57727112224777) (lf 57727112224777)) (lf 15034097868) (lf 16175194321)) (node (node (lf 1171595) (lf 117658213859356) (lf 1171595) (lf 1171595)) (node (lf 35737416622121) (lf 8117504218126684389388) (lf 35737416622121) (lf 35737416622121)) (lf 12839492374438441861148) (lf 16980599021)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414197357364871227) (lf 127555966140476) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 130307766132901) (lf 3244303)) (node (node (lf 10625756967207516225560) (lf 9150422815860589019164) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559201) (lf 8560280138883256778800) (lf 12953559201) (lf 12953559201)) (lf 16846266603) (lf 3359079))) (node (node (node (lf 1597575) (lf 1116999920441557020) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 103363220307976) (lf 128105521160357) (lf 128105521160357)) (lf 1098999269653364884) (lf 2056437)) (node (node (lf 86871016292486) (lf 136350046027806) (lf 86871016292486) (lf 86871016292486)) (node (lf 864788446912544936) (lf 127552879132686) (lf 864788446912544936) (lf 864788446912544936)) (lf 69825364418591) (lf 1720444884026638398)) (node (node (lf 33537319477261) (lf 954857689203769368) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 122060555403356) (lf 106115557187757) (lf 106115557187757)) (lf 131407143526599) (lf 3326245)) (node (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 129755660517446) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307497500845) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1035945575126450262) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 81373255860236) (lf 130304007577765) (lf 130304007577765)) (lf 8120967255) (lf 7852564533)) (node (node (lf 99516339626131) (lf 12483657786) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163456660) (lf 90169885884436) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332690051153) (lf 17114734817)) (node (node (lf 121508719730829) (lf 7895918118056491204636) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 127554087092256) (lf 4362592303) (lf 4362592303)) (lf 66527500754985) (lf 3522869)) (node (node (lf 125906229436579) (lf 9150611973642008690728) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679555) (lf 130857722298476) (lf 1679555) (lf 1679555)) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (node (lf 7449485359) (lf 6936714439023520940044) (lf 7449485359) (lf 7449485359)) (lf 8255152219) (lf 8523849851)) (node (node (lf 10268893331) (lf 102266661453876) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 8707854076080038838292) (lf 8120639541) (lf 8120639541)) (lf 123709890896033) (lf 1144052859925168320)) (node (node (lf 122608365592719) (lf 1135001674567352348) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 127554355527716) (lf 17114325151) (lf 17114325151)) (lf 136905372803301) (lf 3211601)) (node (node (lf 3154452519) (lf 8265096203806836424750) (lf 3154452519) (lf 3154452519)) (lf 1062970472298815628) (lf 62129856946225) (lf 13087703092)))) (node (node (node (node (lf 286727) (lf 17046790270) (lf 286727) (lf 286727)) (node (lf 89464347826474012186542088) (lf 78074452492296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14430150867) (lf 132507057856721)) (node (node (lf 17985404941) (lf 131951865233436) (lf 17985404941) (lf 17985404941)) (node (lf 1369129474381430824) (lf 8707863078881247084556) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 123709890928797) (lf 16980549869)) (node (node (lf 101715094446217) (lf 131956428636256) (lf 101715094446217) (lf 101715094446217)) (node (lf 16778756283) (lf 1704016) (lf 16778756283) (lf 16778756283)) (lf 1062977070778040484) (lf 3195157)) (node (node (lf 123705863954589) (lf 8855392004271011168284) (lf 123705863954589) (lf 123705863954589)) (node (lf 7121298999747529801888) (lf 108864268189756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68727060930661) (lf 3178861))) (node (node (node (lf 1335443) (lf 125357413204068) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 114358336749576) (lf 128104984289417) (lf 128104984289417)) (lf 122609976631495) (lf 2056403)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 8117504219226196017166) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 123710025162911) (lf 17114718399)) (node (node (lf 51129237020685) (lf 8855301930079440338968) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 90170691190816) (lf 139101174472885) (lf 139101174472885)) (lf 1044962122311188646) (lf 3195179)) (node (node (lf 11208532131) (lf 8264898036627138740254) (lf 11208532131) (lf 11208532131)) (node (lf 860231) (lf 127557308317776) (lf 860231) (lf 860231)) (lf 8855504637150434525356) (lf 3424633))) (node (node (node (lf 11074183301) (lf 1035953271707844708) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 96766418878476) (lf 103915460010125) (lf 103915460010125)) (lf 8120885273) (lf 16712114357)) (node (node (lf 99516339658901) (lf 15033794656) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319459988) (lf 8781442893991406600212) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 53332689952801) (lf 16980582625)) (node (node (lf 990895282853224588) (lf 8264898035527627112476) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 8560280130087163756576) (lf 8523341883) (lf 8523341883)) (lf 62129454227497) (lf 3359035)) (node (node (lf 125906229469349) (lf 1080959579624177710) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794243) (lf 8560280156475442823248) (lf 1794243) (lf 1794243)) (lf 132507192058031) (lf 10201686040))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 8781442889593360089100) (lf 131403519221927) (lf 131403519221927)) (lf 14832853203) (lf 16980599019)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 114359947362336) (lf 8120639513) (lf 8120639513)) (lf 6913040483) (lf 3547567)) (node (node (lf 999903581619609742) (lf 8412499009715336232988) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 35737953509409) (lf 8191345250811324891172) (lf 35737953509409) (lf 35737953509409)) (lf 1117024664621465828) (lf 3195229)) (node (node (lf 11745435815) (lf 8486457139288823463994) (lf 11745435815) (lf 11745435815)) (lf 5436465167) (lf 62129722695761) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 1035935126880305176) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 114358336749576) (lf 128104447402149) (lf 128104447402149)) (lf 8043744303020015894674) (lf 132507057660081)) (node (node (lf 918828891447050372) (lf 92369580261406) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526761) (lf 87970459942926) (lf 97318524526761) (lf 97318524526761)) (lf 9298167940976811278492) (lf 16980484285)) (node (node (lf 828750302635278484) (lf 131956697071716) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026781) (lf 1933420) (lf 35738222026781) (lf 35738222026781)) (lf 1892455) (lf 3178785)) (node (node (lf 123705863938201) (lf 8265105201110486532124) (lf 123705863938201) (lf 123705863938201)) (node (lf 1728707) (lf 127555966140476) (lf 1728707) (lf 1728707)) (lf 132507057873125) (lf 3342701))) (node (node (node (lf 1089541) (lf 963877534721294388) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 129751499767816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122060220809366) (lf 8389599349)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136868) (lf 96766955749396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 140202699579551) (lf 1148555359906676926)) (node (node (lf 88521223348365) (lf 8855392002071987912728) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971869) (lf 8191147090228696973344) (lf 139100905971869) (lf 139100905971869)) (lf 62129454243941) (lf 3178801)) (node (node (lf 55528894308389) (lf 1026915284315570216) (lf 55528894308389) (lf 55528894308389)) (node (lf 663561) (lf 127558113624156) (lf 663561) (lf 663561)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1543626759) (lf 1117019164512288870) (lf 1543626759) (lf 1543626759)) (node (lf 846773498580074636) (lf 120955675049996) (lf 846773498580074636) (lf 846773498580074636)) (lf 991317) (lf 16443547861)) (node (node (lf 117110136316053) (lf 16644407416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 114359142055956) (lf 1515687) (lf 1515687)) (lf 6510223393) (lf 16980385985)) (node (node (lf 52229017165847) (lf 9150341751067296202780) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953575599) (lf 96768029491236) (lf 12953575599) (lf 12953575599)) (lf 8121098345) (lf 3440961)) (node (node (lf 125906229436549) (lf 1116994973712973882) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 8707908158857985982556) (lf 1925259) (lf 1925259)) (lf 1144046262788374758) (lf 10604339230))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384938639) (lf 114358605185036) (lf 131403384938639) (lf 131403384938639)) (lf 1126021967399051474) (lf 17114816699)) (node (node (lf 14429642887) (lf 131953878499386) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 130852622024736) (lf 16711622837) (lf 16711622837)) (lf 8634112179769926238370) (lf 3178765)) (node (node (lf 35736342749213) (lf 9371729701549977747484) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421873) (lf 108863462883376) (lf 106115691421873) (lf 106115691421873)) (lf 1117024664621465768) (lf 3342685)) (node (node (lf 15503515811) (lf 9150548947436481200212) (lf 15503515811) (lf 15503515811)) (lf 7449862223) (lf 13577312605488510992432) (lf 15033524320)))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 6936714436824497684488) (lf 101716705222821) (lf 101716705222821)) (lf 134155184283858) (lf 16174948529)) (node (node (lf 1216014782356905990) (lf 116558836432926) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751766697) (lf 108861181181966) (lf 106114751766697) (lf 106114751766697)) (lf 69825498701911) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 120960238452816) (lf 68723570860061) (lf 68723570860061)) (lf 128108608643271) (lf 3326241)) (node (node (lf 1008894837821505688) (lf 9298167905236374257692) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023044231) (lf 114362497499206) (lf 127008023044231) (lf 127008023044231)) (lf 132507057823949) (lf 3309935))) (node (node (node (lf 1409392645) (lf 963877535526600768) (lf 1409392645) (lf 1409392645)) (node (lf 163834346455074) (lf 78074720927756) (lf 163834346455074) (lf 163834346455074)) (lf 6510272597) (lf 8389566565)) (node (node (lf 83418980840616371656237060) (lf 138549740404776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 6936696429023057936404) (lf 103916265447573) (lf 103916265447573)) (lf 1144037465621446814) (lf 17114833089)) (node (node (lf 121506840682637) (lf 9150593950447406153752) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401632412) (lf 108862389141536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66528037642343) (lf 3326257)) (node (node (lf 95119098552483) (lf 8855301938875533361192) (lf 95119098552483) (lf 95119098552483)) (node (lf 876623) (lf 129757271130206) (lf 876623) (lf 876623)) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 10134560903) (lf 11543969816) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 130851279847436) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 794649) (lf 16712114409)) (node (node (lf 7822230220957885309074) (lf 116559910174766) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1368215) (lf 129752305074196) (lf 1368215) (lf 1368215)) (lf 15101321425) (lf 16175079617)) (node (node (lf 105014166282383) (lf 954857689472204828) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 108862657576996) (lf 12819325087) (lf 12819325087)) (lf 128108608659625) (lf 3195211)) (node (node (lf 8412526037914533249156) (lf 1035953270164340836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027432077) (lf 1144045712696983726) (lf 1409163))) (node (node (node (lf 756688309476966532) (lf 98966515908636) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731410574) (lf 129751768203276) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 68725987057693) (lf 68726792364093)) (node (node (lf 2214797333) (lf 131954281152576) (lf 2214797333) (lf 2214797333)) (node (lf 16711622825) (lf 120958090969136) (lf 16711622825) (lf 16711622825)) (lf 13134604255219359170596) (lf 3293453)) (node (node (lf 53330676293661) (lf 9297969746852769595420) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575585) (lf 127555160834096) (lf 12953575585) (lf 12953575585)) (lf 893035) (lf 3342687)) (node (node (lf 8486285992611741450374) (lf 8855464092651374805076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7584096337) (lf 132507192107185) (lf 15436636262))))) (node (node (node (node (node (lf 286725) (lf 16644595832) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 9150666050922397696102) (lf 57727649128457) (lf 57727649128457)) (lf 16107839692) (lf 16175194289)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 8191345237617185357836) (lf 62125695688745) (lf 62125695688745)) (lf 12839492372788973043740) (lf 16980599005)) (node (node (lf 88520954929289) (lf 123159664394326) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752224443) (lf 129754989428796) (lf 12752224443) (lf 12752224443)) (lf 134706081079461) (lf 3260687)) (node (node (lf 10625756967207516209176) (lf 9297996768450533867548) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115288670369) (lf 8707854091473201627184) (lf 106115288670369) (lf 106115288670369)) (lf 16846282987) (lf 3408231))) (node (node (node (lf 1204363) (lf 954855489308098600) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 7305757404690416893960) (lf 128104447385737) (lf 128104447385737)) (lf 134155184283796) (lf 2007267)) (node (node (lf 95667109314694) (lf 139648580960286) (lf 95667109314694) (lf 95667109314694)) (node (lf 8855301943827497320616) (lf 129751902421006) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 105784551419033653416149022) (lf 17114816751)) (node (node (lf 51129505521677) (lf 1008900884732313624) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 127558113624156) (lf 103916399599773) (lf 103916399599773)) (lf 131407143297191) (lf 3424553)) (node (node (lf 303139) (lf 9150666010240467468316) (lf 303139) (lf 303139)) (node (lf 663623) (lf 130855172161606) (lf 663623) (lf 663623)) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1117010368419266646) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 7674512144379207122956) (lf 103915728511117) (lf 103915728511117)) (lf 6510272537) (lf 16980582645)) (node (node (lf 117108525670547) (lf 12886310976) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520925860) (lf 7305649324896429572116) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 53332690051105) (lf 17114734785)) (node (node (lf 846764701413179532) (lf 8264852999531353325596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592287) (lf 129753110380576) (lf 4362592287) (lf 4362592287)) (lf 7047274537) (lf 3359031)) (node (node (lf 99517413531813) (lf 8855473075661373751336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 8191345269503022563398) (lf 1794253) (lf 1794253)) (lf 132507192090855) (lf 3408255))) (node (node (node (lf 13355835527) (lf 116558433779736) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 90169349013516) (lf 61026184060943) (lf 61026184060943)) (lf 6376087635) (lf 8389615675)) (node (node (lf 10671562903) (lf 105565196386356) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 96767761055776) (lf 4362543145) (lf 4362543145)) (lf 15101304993) (lf 1144050660901912768)) (node (node (lf 855771900802154638) (lf 6862972507520915324956) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9371810785588751483038) (lf 129753378816036) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 132506789388457) (lf 3293521)) (node (node (lf 6912548903) (lf 8412670156396781273134) (lf 6912548903) (lf 6912548903)) (lf 5436465223) (lf 62129856913489) (lf 12483387450)))) (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (node (lf 89464347826477860678565896) (lf 81372987424776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14698602707) (lf 132507057856689)) (node (node (lf 147336437276676) (lf 136349911810076) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155862660497448) (lf 8781650055176219508748) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 9298167940976811344076) (lf 16980549853)) (node (node (lf 101715631349897) (lf 138553498501216) (lf 101715631349897) (lf 101715631349897)) (node (lf 16778772667) (lf 1802332) (lf 16778772667) (lf 16778772667)) (lf 1099005867797004452) (lf 3227925)) (node (node (lf 106113677910169) (lf 9150539909450900865052) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 114361826410556) (lf 1597507) (lf 1597507)) (lf 1639371844329750628) (lf 3195245))) (node (node (node (lf 1597587) (lf 131954482970736) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 120955406614536) (lf 128105521160329) (lf 128105521160329)) (lf 118211661586583) (lf 1859795)) (node (node (lf 14161191059) (lf 102265856147496) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863656) (lf 8707854072781503954958) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 140202833862815) (lf 17114587327)) (node (node (lf 51131384569877) (lf 7896161310237346398232) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 96767761055776) (lf 106115557073053) (lf 106115557073053)) (lf 1071984270166769830) (lf 3244331)) (node (node (lf 15235063971) (lf 1008900885134966814) (lf 15235063971) (lf 15235063971)) (node (lf 581641) (lf 129756331606096) (lf 581641) (lf 581641)) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 738671712145571973) (lf 1080989267981631588) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 130304812884133) (lf 103363488743436) (lf 130304812884133) (lf 130304812884133)) (lf 794709) (lf 16980549861)) (node (node (lf 117108525703317) (lf 15302230116) (lf 117108525703317) (lf 117108525703317)) (node (lf 466983) (lf 103364025614356) (lf 466983) (lf 466983)) (lf 6510321745) (lf 16980582593)) (node (node (lf 990895282651824268) (lf 8412471988117571960860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341871) (lf 8707854082677108604960) (lf 8523341871) (lf 8523341871)) (lf 8121032805) (lf 3350935)) (node (node (lf 125905424130181) (lf 837768498280611892) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925315) (lf 8707854109065387671632) (lf 1925315) (lf 1925315)) (lf 140203907735727) (lf 13087473688))) (node (node (node (lf 2751668233) (lf 131951596797976) (lf 2751668233) (lf 2751668233)) (node (lf 105015240155279) (lf 103363488743436) (lf 105015240155279) (lf 105015240155279)) (lf 16846135515) (lf 16980599003)) (node (node (lf 14429642899) (lf 105565599039546) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 120957017227296) (lf 12953526453) (lf 12953526453)) (lf 15504023779) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 8855220867485170778140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568176) (lf 8707854084876131860516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150666052579048063144) (lf 3244381)) (node (node (lf 11342766215) (lf 9150539925943575281722) (lf 11342766215) (lf 11342766215)) (lf 6375989319) (lf 62129722695729) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 1116999920173121560) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 127552476479496) (lf 97318121824393) (lf 97318121824393)) (lf 6241820693) (lf 16175145169)) (node (node (lf 918828892453707914) (lf 11544018974) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751783081) (lf 90169483231246) (lf 106114751783081) (lf 106114751783081)) (lf 9298154428528259072156) (lf 16980353213)) (node (node (lf 828746454143238280) (lf 136354743648356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311931) (lf 1949806) (lf 68723839311931) (lf 68723839311931)) (lf 61029942616135) (lf 3211553)) (node (node (lf 123708011454621) (lf 9371909845535072895004) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 129754989428796) (lf 1859779) (lf 1859779)) (lf 132507057873069) (lf 3162479))) (node (node (node (lf 872488965) (lf 954865384912748602) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 7674737322161552801800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211594469526) (lf 8121131109)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716799950966136852) (lf 103364025614356) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1144037465621479638) (lf 17114833145)) (node (node (lf 103914654638229) (lf 9150539907251877609496) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 8560081971703559094304) (lf 139100905906333) (lf 139100905906333)) (lf 66527500755045) (lf 3211569)) (node (node (lf 55528088969221) (lf 1035922483570327592) (lf 55528088969221) (lf 55528088969221)) (node (lf 7047094281) (lf 129757136912476) (lf 7047094281) (lf 7047094281)) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 2617368583) (lf 1117024662070427760) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025444) (lf 122055186694156) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 696345) (lf 16443547829)) (node (node (lf 117110136348821) (lf 16912842876) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 120956211920916) (lf 1515671) (lf 1515671)) (lf 123710025212113) (lf 16712081633)) (node (node (lf 52229017165839) (lf 810742501396086812) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 103365099356196) (lf 12953575583) (lf 12953575583)) (lf 66528037642281) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 1008922876307046484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173263921290) (lf 8781695135152958406748) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 1080995317913796782) (lf 13087522846))) (node (node (node (lf 756688309476966532) (lf 92369446043676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 120955675049996) (lf 855780697969049742) (lf 855780697969049742)) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 7895918115861830975622) (lf 136351925076026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 1343524) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3195149)) (node (node (lf 35736342749209) (lf 6862999529118679597084) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575613) (lf 114361021104176) (lf 12953575613) (lf 12953575613)) (lf 1117024664621449384) (lf 3162463)) (node (node (lf 11745419399) (lf 8412724220483030745172) (lf 11745419399) (lf 11745419399)) (lf 6375989263) (lf 132507192107241) (lf 15033983072)))) (node (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 90169080578056) (lf 97318121808009) (lf 97318121808009)) (lf 120960574963860) (lf 8892402629997261095088)) (node (node (lf 1216014783430647814) (lf 117658348077086) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030833321) (lf 114358739402766) (lf 132503030833321) (lf 132503030833321)) (lf 53332690001951) (lf 2089087)) (node (node (lf 18143888187405) (lf 138555109113976) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 122059750096976) (lf 35738221977629) (lf 35738221977629)) (lf 131407277777095) (lf 3195173)) (node (node (lf 1008911880453079196) (lf 9371954881531346681884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200121538) (lf 120959567364166) (lf 126458200121538) (lf 126458200121538)) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 2483134469) (lf 963886881576763476) (lf 2483134469) (lf 2483134469)) (node (lf 163834346553378) (lf 81373255860236) (lf 163834346553378) (lf 163834346553378)) (lf 712789) (lf 8389566549)) (node (node (lf 86321931657363) (lf 139649252048936) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 87970862596116) (lf 101716973625493) (lf 101716973625493)) (lf 1144036915530088606) (lf 17114800369)) (node (node (lf 121508719763613) (lf 8855464059666025971736) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808193998979228) (lf 114359947362336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7584161895) (lf 3391797)) (node (node (lf 99517145063587) (lf 8412670153098246389800) (lf 99517145063587) (lf 99517145063587)) (node (lf 876611) (lf 130856782774366) (lf 876611) (lf 876611)) (lf 69826438291503) (lf 3441021))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 6936696424625011425292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120967193) (lf 16712016057)) (node (node (lf 7822230218758660702340) (lf 123156980039726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104465954029718) (lf 130851816718356) (lf 104465954029718) (lf 104465954029718)) (lf 123710025113761) (lf 1144052860462170336)) (node (node (lf 122606352326799) (lf 1008900885000749084) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 114360215797796) (lf 17114325179) (lf 17114325179)) (lf 136905372803303) (lf 3293515)) (node (node (lf 8412526040113556504708) (lf 1117018063457157220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906611405) (lf 1974385) (lf 1597612))) (node (node (node (lf 92369178402950) (lf 102265050841116) (lf 92369178402950) (lf 92369178402950)) (node (lf 8781505959783715618958) (lf 130851279847436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 68725718556701) (lf 14020088513050675347548)) (node (node (lf 1677893641) (lf 138551351017536) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 122057602613296) (lf 16711622809) (lf 16711622809)) (lf 130307766132963) (lf 3326221)) (node (node (lf 53330676293657) (lf 7084387479601361141788) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171377) (lf 129754184122416) (lf 106115557171377) (lf 106115557171377)) (lf 909419) (lf 3391845)) (node (node (lf 1384489) (lf 9150593984532266614870) (lf 1384489) (lf 1384489)) (lf 1513271053890756686) (lf 16175194345) (lf 16107266160))))) (node (node (node (node (node (lf 548869) (lf 16912572540) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 76974940848136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 131956429430988) (lf 132507191877809)) (node (node (lf 147336437276676) (lf 125354795368476) (lf 147336437276676) (lf 147336437276676)) (node (lf 62126769446959) (lf 8707854071681992327180) (lf 62126769446959) (lf 62126769446959)) (lf 12839492374438441811996) (lf 16980598973)) (node (node (lf 88520954912905) (lf 131955757547606) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451705696443) (lf 130854501072956) (lf 137451705696443) (lf 137451705696443)) (lf 1099008067021611234) (lf 3293455)) (node (node (lf 88521357631641) (lf 9298023790048298139676) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953526433) (lf 8781641067768174051376) (lf 12953526433) (lf 12953526433)) (lf 1126030764565946594) (lf 3424615))) (node (node (node (lf 1335435) (lf 1008898684836642856) (lf 1335435) (lf 1335435)) (node (lf 101716705222793) (lf 8117414143935113560072) (lf 101716705222793) (lf 101716705222793)) (lf 1761367) (lf 2007251)) (node (node (lf 95668115988618) (lf 11544100904) (lf 95668115988618) (lf 95668115988618)) (node (lf 1080961229026328744) (lf 130851414065166) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123710025195735) (lf 17114816735)) (node (node (lf 51131384602653) (lf 1116987275789402136) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 129757136912476) (lf 139100906021037) (lf 139100906021037)) (lf 1071984270166999238) (lf 3457321)) (node (node (lf 319523) (lf 9298275991627431346204) (lf 319523) (lf 319523)) (node (lf 7047094343) (lf 120960238452816) (lf 7047094343) (lf 7047094343)) (lf 9298240007368016167116) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1080987063388209219) (lf 10000375941) (lf 10000375941)) (node (lf 130304812916909) (lf 8117234002149041668108) (lf 130304812916909) (lf 130304812916909)) (lf 991319) (lf 16712114405)) (node (node (lf 117110136283283) (lf 14228488276) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675520925844) (lf 96766955749396) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6510338129) (lf 17114603713)) (node (node (lf 990879889489035404) (lf 9371657643955939688476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523358271) (lf 130852622024736) (lf 8523358271) (lf 8523358271)) (lf 66528037642341) (lf 3424567)) (node (node (lf 95119098552453) (lf 9150620980841263448104) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925325) (lf 8707863110767084290118) (lf 1925325) (lf 1925325)) (lf 132507192090799) (lf 3441023))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 8191093036038052151308) (lf 7449468943) (lf 7449468943)) (lf 8255168603) (lf 8523833435)) (node (node (lf 10268893319) (lf 125356405981236) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 103364830920736) (lf 8120705081) (lf 8120705081)) (lf 15101206689) (lf 1135043461647171776)) (node (node (lf 999887088878010510) (lf 7822203199355556839452) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1581121) (lf 130852890460196) (lf 1581121) (lf 1581121)) (lf 136904835899561) (lf 3342673)) (node (node (lf 6912598055) (lf 8855446057362144362542) (lf 6912598055) (lf 6912598055)) (lf 6376005711) (lf 62129856913457) (lf 13087752250)))) (node (node (node (node (lf 548883) (lf 954870333587488792) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 8191020976244990836744) (lf 97318121824421) (lf 97318121824421)) (lf 14430134419) (lf 16175177937)) (node (node (lf 774704907278172292) (lf 138548935098396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369155863667154990) (lf 81373390077966) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 8265136760400524181660) (lf 16980549821)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 1818718) (lf 1548349) (lf 1548349)) (lf 1099008066820260004) (lf 3277077)) (node (node (lf 123705863954585) (lf 9298113862040845713436) (lf 123705863954585) (lf 123705863954585)) (node (lf 581699) (lf 120958896275516) (lf 581699) (lf 581699)) (lf 1639378441600868458) (lf 3260781))) (node (node (node (lf 1597603) (lf 138551552737404) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 122054918258696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976533143) (lf 137455329886418)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8781650056275731136526) (lf 1482805) (lf 1482805)) (lf 140202699612375) (lf 140204578824383)) (node (node (lf 51131384569869) (lf 8265096191712208519192) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 7305703374689027883040) (lf 103915996946589) (lf 103915996946589)) (lf 1071983720075411622) (lf 3309867)) (node (node (lf 124255955353763) (lf 8265096195010743402526) (lf 124255955353763) (lf 124255955353763)) (node (lf 7047012361) (lf 130855843250256) (lf 7047012361) (lf 7047012361)) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 1105927) (lf 1117018065000661092) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1146892) (lf 130303739076749) (lf 130303739076749)) (lf 8120967253) (lf 16980549845)) (node (node (lf 99516071190661) (lf 15436447846) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103722518) (lf 8117414150532183326740) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510321697) (lf 16980517089)) (node (node (lf 8117414157133615890572) (lf 8486258964412544385052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 8781641058972081029152) (lf 8523341855) (lf 8523341855)) (lf 66527500738601) (lf 3375425)) (node (node (lf 99517413499013) (lf 864790096044884020) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925339) (lf 8560289163674697580624) (lf 1925339) (lf 1925339)) (lf 131407411994799) (lf 10470121500))) (node (node (node (lf 9740061028098481635332) (lf 136349643374616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 8117414146134136815628) (lf 131404458762415) (lf 131404458762415)) (lf 14967070931) (lf 16980598971)) (node (node (lf 10671546503) (lf 116560715481146) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 127554087092256) (lf 12416622761) (lf 12416622761)) (lf 15772475619) (lf 3178761)) (node (node (lf 999903581552427150) (lf 9150368772665060474908) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806208975238779568160) (lf 8781650068370359042084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1080992019110461608) (lf 3277149)) (node (node (lf 15503532199) (lf 8265105231896812109908) (lf 15503532199) (lf 15503532199)) (lf 7449731143) (lf 62129722499121) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 756690508633669660) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 87970057289736) (lf 128104984289447) (lf 128104984289447)) (lf 121510330785941) (lf 16175145137)) (node (node (lf 7527046286980775231620) (lf 95668115193886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849705) (lf 96766553096206) (lf 132503030849705) (lf 132503030849705)) (lf 9298167940976408625308) (lf 139104664527069)) (node (node (lf 828750302635278472) (lf 131956831289446) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 114362497499206) (lf 33539064504349) (lf 33539064504349)) (lf 13208364209916567371814) (lf 3277089)) (node (node (lf 123708011454617) (lf 8855446047466539712540) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 130854501072956) (lf 1630279) (lf 1630279)) (lf 130307900350637) (lf 3211631))) (node (node (node (lf 1409359877) (lf 954870335869190202) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 8191246156226359771144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 122060220711062) (lf 8121131093)) (node (node (lf 83418980732527781374738436) (lf 131952670539816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741415444) (lf 1212436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1008928926708973726) (lf 17114833137)) (node (node (lf 121506840682645) (lf 8265105198911463276568) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808194401697964) (lf 8117414157129253093408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7047274597) (lf 3260721)) (node (node (lf 10773348921001831055364) (lf 7822203205952626606120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860169) (lf 130856648556636) (lf 860169) (lf 860169)) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (node (lf 1062946280693858444) (lf 127552744914956) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8120868889) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 102266258800686) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564839) (lf 122055723565076) (lf 1564839) (lf 1564839)) (lf 15101321437) (lf 16712081601)) (node (node (lf 88521357582479) (lf 837764099160358940) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 7305757420083579682852) (lf 17114341567) (lf 17114341567)) (lf 7584161833) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 1117009267364134996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832771277) (lf 8781713149551467921500) (lf 14832771277) (lf 14832771277)) (lf 1144046262788374702) (lf 11275427880))) (node (node (node (lf 83572078723204) (lf 11544002588) (lf 83572078723204) (lf 83572078723204)) (node (lf 1071961176731410598) (lf 122055186694156) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 68725987057749) (lf 2072701)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 108862657576996) (lf 12953526425) (lf 12953526425)) (lf 59930430971941) (lf 3244301)) (node (node (lf 53330676293663) (lf 7084360458003596869660) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 120958090969136) (lf 106115691323553) (lf 106115691323553)) (lf 1925227) (lf 3211615)) (node (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (lf 7449731087) (lf 16175194349) (lf 15301959780)))) (node (node (node (node (lf 1204359) (lf 1026927927893983260) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 96766150443016) (lf 128104984289445) (lf 128104984289445)) (lf 1098999269653364884) (lf 1007715)) (node (node (lf 1216014783430770703) (lf 123155906297886) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607917) (lf 120955809267726) (lf 132504104607917) (lf 132504104607917)) (lf 69825498701855) (lf 1720444884832075838)) (node (node (lf 33537319477269) (lf 8855139800492854706200) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 129756331606096) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777063) (lf 3227941)) (node (node (lf 1008911880453079192) (lf 8855464061865049227292) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117661100425350) (lf 122059079008326) (lf 117661100425350) (lf 117661100425350)) (lf 139104127590605) (lf 3441009))) (node (node (node (lf 2483200005) (lf 1008922877850550356) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 5903624713299868942348) (lf 103915728511141) (lf 103915728511141)) (lf 8120885333) (lf 8389566517)) (node (node (lf 99516071190675) (lf 11678351406) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 7305631310497920057364) (lf 103915996881045) (lf 103915996881045)) (lf 1843297) (lf 17114800353)) (node (node (lf 103914386137229) (lf 6420178592157042720796) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 120957017227296) (lf 1564735) (lf 1564735)) (lf 62129454243881) (lf 3424565)) (node (node (lf 125905424130211) (lf 8486529186987256873000) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 129757942218856) (lf 876635) (lf 876635)) (lf 110621361578709332567834702) (lf 3539325))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 87970325725196) (lf 1433647) (lf 1433647)) (lf 991257) (lf 136905574121656)) (node (node (lf 7822230220957683957892) (lf 131953073193006) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 8117459186528457113620) (lf 4362543157) (lf 4362543157)) (lf 15101321377) (lf 1144052860462170304)) (node (node (lf 122608365609119) (lf 1080958479038808092) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 120957285662756) (lf 12819226783) (lf 12819226783)) (lf 132506789404841) (lf 3342667)) (node (node (lf 8412526040113757855876) (lf 1117019162968784998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14832738445) (lf 62129856946281) (lf 13087653934))) (node (node (node (lf 92369178402948) (lf 105563585773596) (lf 92369178402948) (lf 92369178402948)) (node (lf 1071961176664227982) (lf 8191246158425383026700) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12839492374438441861204) (lf 14020088513050675347516)) (node (node (lf 2214797321) (lf 123159530176596) (lf 2214797321) (lf 2214797321)) (node (lf 9150449853405299277976) (lf 1540156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 130307497681061) (lf 3162383)) (node (node (lf 10625756950164884652056) (lf 7822257242551085383708) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 130853695766576) (lf 106115557105825) (lf 106115557105825)) (lf 16040960235) (lf 3457381)) (node (node (lf 26940786647049) (lf 8855473108646722584676) (lf 26940786647049) (lf 26940786647049)) (lf 132506252353741) (lf 132507192074449) (lf 16107044931))))))
set_option maxRecDepth 524288 in
private def p21799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d26a3c05f1a8b041c6a1c04300ed1e6e13482dc8ef31de43cd4d418af6324269fc38519c3016c6704d3d86ee09bc1554ce180ba0b7209dc08107be04ec670407f845601f603e801300fd34ee1eb84e1080d34e633d84829a6f03fc26781849933010c64c41df84460b720ebc1df0032075a052c08300c609cc0524d3588d618ba699c22d05b934360a5887695d734345754d3180560372629c2f507151dae629876a9a5f15d42b984ed0a5d2b9e32d86e6949b29345738125160134b62708cfe8deb1ed437a4d2b87ae13842014d2987b63402693c1c90465349626e8402964729540978b229a4719ec2c74d21806a08140448c29052132ce65983c51a01347e614828e9a3b13742044d1b80b233b261ec0811879346668c8123024e294a68ccaed025e29220b2c35f02c9345e26d8cfe96370da414747878f5a1e1a528ca51025e2c6a39dc74d0e753456205862e9a270bdc03a4d118cba0b72687c02103b134360918a509a17180c684c3db0809341e0728c969a0b03fc0bf4d0381f600dc05b478d8f1a1ed43b14cd58dc633542eb4d0189b61bfa67fc3db08051c2e3da870a99fb180c2044cfb85b20e2a67cc4d507ae100a3d2c0f108691c363d2870c99ef07ac13b4ccd810612dc051840b199933d617e82dc990311a46404cf380b2010403c471b8e9a1c6a659c15d1965029e04180a699e30da40c04cef994e0b7432e86e699db010c03d4cb389be32ca675c6b10971138e1eb84e3080533a63018ce78d52175a672c66f060d338e1ca862e99c301040484cdf85ee0e2a66ecc250f15336e08582dc99b3139c2034cd787b6139c2014cd584be0d9c1474cd384b22342668c10905b91bf63a686fc8f33016461a47178f321c5a394c7290f661cca667c7b50ed51d1e3a382ce999b018421a4ccb8972332625d8cc788de10d2662c4690971330e23486a909ae12e265fc081197d33060418cbf80b2028a65ec123011532ee01a808899571ce43b243bb877632aa65cc22100f532de2698a5e996b134c59f4cb38d5212e2343c6870d1e18ba658c05f074132be1008c2e995b0f1c2fe851d0ba532ae6528088995319ec097858f17f2022a653c37b070e0b72652cbf90b1d2d2626684d316912a162668a84994700d41028c2c994314741d04c9f8dce173437047398ef21ce264ec6a90db9326e5f683a0993308b4085807a810f00ec08e8086992f01e403b82f9022532560ab815b05b9324e0f28bdc992300ec0468bf90b191e463bc8790991f03b42194c8d85f608da645c6630b721a7a644c0cb190f0bc416346ff8c06101a377c6ff0f661bba642c615080d320e04182d505a205ba640c4d9092531fe0fe807a8ebf1d7c1e04c7d8dfa1d343b34c7b89ca124a63cc35b060931de01d80888de31e943784c7384ea07dc2e94c5b87a212e463984b48f83316c3e04c758f6a1e323a8c751056931ce041835502cb03c40b247c38f861f02638c40b08691d563aa87570f7d1cfe3d6873e8e971f0c3a54c6f86be09d2636c55f18d707bc2954c6989fa18ba633c16b056931960f5827e98c70d842ea4c61825a294a3a1c5fb0a111bae375874298bf0cac1768c5d8ca20b1a62dc7c30f4d1c9e3d0872698b31d4c3d5c7ad0f5505ae39e87a882cf059c16c816a98af05fc62ac6f518a71ed438a4c518dd61d523d1c4ed0a0d1e261a883048ddb1e843c446218dda1e8c3104c4f89da14aa3a8c7510e7b1eec39e47458dda1d1416747258f5a1c923c1c7c30f0531360fb85cb0a592ac60928ab0989719cc31747cb80da1f2a13dc57b0b1d09e613c82d704f5249e09b81a09247249c2278922989306ac0fd470f8f321c3a210c40b08410c2e337830a905303a4413c40b0865209632389368a23209c414844f1049142e0f984f10a51046628586250a21044608c82d50221311e16882d70469311617c8236988704cc620c081008e024261fc081049e0f840248092987b0f7c023814101210e861c883a0884b0bd417c819e883b107431384249877188c315841a92770904049493981d2045a11cc1ef0a5908ce11982d3047124de17d865e926b24dc49a8939087624ea61cc0d3084130de17e865e926f24b449b843f125d24b6221844f125930d604180a4986707dc618c4ed0a5130be01e8c2d811230ae1468c298dea1ed439a4c278106028c052807900ee03c41af82f917d92fde0408bf6984b1ecc394476f8df21cbe3cc876e8dd31ba43974c238afe0f52610c613080d1c863bc8720983f11bc317472b8f6a1caa60ec2650139306e04e8bfb97f61caa5fac03d17ea022260cc5ff0809305e2be8263047530561158078982701e403b8c1185f208c2607c5e30b1930362bd858c98170d4c13f4c09843a01e2603c7290f661bca602c0570139300e11280788bf30f642fc840498031bcc5ffc7b30dfd2ff608282dc97f71ed43804bf98f221de437d4bf787b6024a5fac1b70dee1c7e3d2871e97e713dc2c64bf188ee18f43404bef817a03240184bed83de0b72184c35d0ce60c220e6c1bf039a00c25f5c2f70322044a5f4c34502ee0dc25f3c5d117cb07dc2974be397c628142a589c697c714cc29c89c897c307bc2944931889e1174221893093e314cc27584f8926324c44f8822981d210ca10bc229042e0b725efc2df06220db25eec4eb0a2d2f6e0dd81c70061) (q (ReplayFast.packedGroup 6 0xc4c4aa831112b10c4e18e8313062e273a4e6c2431c590c764ab89cd063a2742573c68d15cd0cee09e833a9cdf0ecc1d68b9a9cdb03940b74a3581a628d2735c3ad174139a607380e30061399e1f5809c9ccb22cc2aa89129cc704f434a84909cc313dc53c4e5f85622a3a72ec5f71c59396e27e8d349bcf03b40184a358cae0b22464c8cb1192110c46949fd87d6027a4fbc6391bcd27ce37587be8f3f1eac3cf49ef8e961eda29ec53d0aa6155c4e3493580ce0e823abc04b01ad11161d583b1076e28d2220c9350eae27bc222844113ed27be4f9845113f91d5e22b8757089627ba72cce591cb6155c2a489c29cb739644e48551140539662a985590a9a270272bc415090139562bc83e90e91394e2f783fc9ca3178c2c74e4f808201da240c12b1ac61dbc240449780be0e7a248c491078a125a726c35f04ed392e1ed80909c930d7c1b084b881df03bc0728076982301dc03c81eb1821391e02085b09c8b02346d3c6fd0f393296652808c9af310546bc4d9b820e010c1bb837f070a369c67080ab1b35390e1f08c409c8331f41fe4de18df61c1c0448001013508f62bd823c8b630f846f045a98b520f1c2d84e3f8b9607dc294466d806207c416e466b8cd619b41ea4e3d869a1a7a71dc0130042077271cc05f194138de37286e30c8a24da706c03d09ee383271ac63d08fa1a02719c065186938c6331869e9c5f0d1c1b74345868a0dba199c333191138b62bf85ac9c57182c714c3d90801389e23483d49c4b00f40444e2380020232359c3630d651e5602487949c431c9c3a04e1f879e16aa70ec3cf091d316632c8c5906d912d626b84b49c37011c0a080969c3300d470bc125011911fe397847e9c2b087c12182ac9c2705740514c0198021bb2708c3890559383e38487668e471c8c3c94e0d8b1a2fe40444e0b98fa0222704c15d0971381e5ff87329c0b135c2494e0384c22ffc6128c1d1c03002c6f44dff8a420b726fec2f1022537ee2bf85d68ebf1c243af4df38caa37ca061c031018607720b0c161014537e6004806e9bef13b431747598f221d626fac05707e2026a6f9c1d10589377607f8ddc9be315ec1e04def997e0d7c3cc416382c632fa6f6c4a5084e0e7a6f5c265013d37a62bd823a8f5b017c1d087ad073d30761fb8c1c9bcf0b8c32c4de585b609da60dcc1b1ad1378e3be867e9bc309240494dbf82aa13146df4ddf9b1236d43848772980b35a45fd8c049a0f341c03b4ddd80a237026edc1f309e206ba6ecc2dd0216346a6ebc0f1086d303e2bc8c0e9a670864699479b87e61d222c1c0a30f3630d220bc4170b053756220817e8f370d7c3cd4d89898a36226e9c469091937460e180309b9f0b440b44dcd8afa08ea6e5c10b19c1372601081da9b8f2fec04f4dc5885a104a6e1c391184537060aa84c91b7f36d40bf87170e0936f602280769b77040c16e4db980d20b726dac3f51b6936de08888569b6b055404d441987ba1a5c20c84949b670bc408b4db1808202426d7c3e1049e012404b409587c2092404a470f8e1e1be26d6c0d70cae03626d5c15d198136a60528c951981160e2c185810c5d369e06b80d90cae0b126d2c1d503b214141634d698afa06946b44da39a6a18bc2c183d49aab15fc2fa8d549b4334fc377c6ef00dd038601581d881b7038400b80da89f31e143ba84f89b3f0d646724d8b8afe090c6c54d9d8de62ffc6a94d9b842a01d26ccc68b0c5d365e1ee8d958d22169a3d9c6fb0de61ba45ff87b29b27002c04e4d9197fa01f269ec2431a7919ce6a987010dea022a1aec35d0ce61aca634c50118d1354e1308c048ddb0fdc1338d52859f1bb41674d8f980e08ea6c6c0a300c20b726c5c5fb0b5535be02080929a7f0fdc6b74c09808a01646044d3d808a17ec10e82a71a7a0ab41358bfd1a7d3626230848097fb04345fe4d7988c235e26c3c6fd0119361630685030b5509060248241011d360e002823a896b1aa425a4d8181d603bc0184d7f97f608ea6bec1a5047535ee28e839c9af313042404d7784c235d4380809c9aeb1cac2bd82610782004411d4d719ae208ea6b9cce100e935c6398875e9adf014460e4d6d8456041c03e4d6b84560aaa6b4c2670475359e02c8d449acb06ac0184d63825600ec0464d618d521b8a6afc21500f9356e0838d5a9abb017c03c4d5b843a01f26acc045043a01d26abc035011933b60838cec84e309c461a4d558a3a175269fcd3f00e933460808cd09aa7014404e4d518eaa1a0261cc0650151309e044800101392f7e1328c04927715e413285c2925b019465047bb8a260e8210ac215044e0b723dcc06501451ed602886f317fe02723d9c09d001608ea3d6c059184d1e8632b8c388f2b020449d475788ba24b23a6c34117bd1c463ab87108e8f1eb43a347318e9a1cc2391c74d0e451c263a6870887831ed41e0471d8f6a1c723bfc7a10efd1df63dd87b88eeb1eec3be47498f661d223aec7b30f291d6e3d9877487831d6c1e047598eba0f023a4c75907810b3e3a482ce9a9f020c0b34c0587e23012645c34d1915323e2078c8e873b0e441ce40a9810602a2209c393082502560408094812f020404b408f8102023a1d1c39107450e7e1c8839e89e70e5427940a38106028a049c081012502460408090904b159c4124d4d8a4a07ea6a5c05f1a9301146044d3588da) (ReplayFast.packedGroup 6 0x3a327d9c3691f613e9e0248fa69c0b11a47024fb184c60a3a27cc4eb09f2145a7cec10b1f39379616c8de49f5f098c46f4fad863e05aa7d3c24b1f4d3eae2f488009f5301041ef8db10126050c12a4cab99560a327d3c13f011d3e960218103015603627d1c2d702d13e86110821105b93e7e07282dc9f3b0af43ab4f9b8af635f25ecc5e90be22f627ccc4cb169137fe64c8dff07413a362be8e8c83bf084c0ef4c49823e061228fc51f18913e5e15f81129c9b1ee47268e329d1b098c2e04aed80b2010465f80ef0f311e363c68e9e8ed7049c2628e8d0ed633c20c0c12303012ac6558811d02562bb2558cab1157137460e98dd081c3005c0704b3784360af40eb49159222244c29d891482c301840b04ac186fe0cf255dcac1025e04ac55d4ac1966e04a45604f958816106a7c9c26d02b602a27c8cf8900f93e3e719826d04d23e246c84f8d820e346a7c5c2470d3216a27c4ce3304da1ee402c822707420e7c0788bec9b9b06946e64da387ba368a7c3c1251b111e6e230857d0f353e163068e829f0701647c0c04318293dfe07580e50ead3a7e2658e9e9efb39040464f7b82ba029a7bcc6550589363664a8d8c9eef03c416e4f758c4618a42864f7387ba1a6409e8c809ee31d743b04f6f86fa0ab27b6c1031a353dae07281129b5b03b46d64ccd8f72333278ec2891e39309e1f58c269b8f099c6e3493b8bc624ea7b4c2431ec105ae171816a9ecf0f6c66c4ef189be3bc2735c3b71cd53d9630d8d3a9c2b183470a4d85848636127a8c3e11ea13c8e2998f229d53010c7544f1b85c63c6a755c0451d553c661a38f0e9d3714e474d4e6389ca398a649c5391925386e1ef8e1a9dcf0f7c773432b86563c6251ac2f114690cce328833298e303a46384f6386fe0ab2601c04518053d8630685030d2216a27afc4dd18413d762708e2a9eb7178c2e04f59844a01f2252c461094936b6074842d1b59318e63185d29e2301147884f5789da156c5f04f5589b2123a7a9c6190809357e5fe8d5e9ea309440494f4f80121c5438580b69e9b0f6430984049e97330472687989e9314bc2b74f479db231f47604f458a2a27fa6c3c04100be361a7a1c76117fe1d8c39582611c023a9a38fc71f0e5930861ec8c209e8302fc0184f3f80a236d2310c6210f6e1a02671c39319c53cf630384049e770e3c23083ed0e913ce61fa8dec9e6f1cac6f4409b82aa0fd4262846101353cd626a84009e6718642044f31831e01da6cfc4610f3509c602c8270864f0c9c6cf416b9e3605ac4fb4d65872201a46b24f2f8a0e0f742114f2d81d2044a795c6650d013ca631d86650b1619fa793c081149b34645264f258cae034c6434f2383ce16dc5ee4c5b87a2316c0c684b89e4318d42a78f0185d219621a5c34b1e0131ce1e9808318e609e278fc0f102dd3c76172855518b318e462c42b58c7e0ad21b7c2e70c660c54332836f0eaa19fa78dc63905653c661768f178ca20b1278ac0cb02893c4e01380151e2308740ec4f0f8cc61a82786c3590bad3c2e130828e9e131f0c34f4dc787ee371c6b44f078d2a124a782c2db04fd27362fd89cc85930bbc32a81cb05913c06334849f0d411d1e3258f0080ab014c02a87469e070bcc1634f0185e6197a77fc2f30c960b1277ec3d30792090c2d64efb8d22096277cc725040d341e1c883931ce91fce3fa87f3006103be1af807700f203bc683810b03d60b7277bc3c508053bd63248c369de707dc13e4ef18d5a057c25c4eef9d6e2efa04dc09b09493bb626383fc9dd7011415c822103a93ba614682e5051d3b9e0a18ed49d8f3b1c5d64ee5834a305a770c4691dc13b8e03283a09dc3135425c4edf9a7e099476ece0705193b560248ed49db70f6c6214ed989a20ff276bc0490496024a69bc369024e34da76ac24b012d3b4e03182769da31a143174ecf8da20682161c2f105853b3607d817e835f06bc0184ecb8afa06942e0873104753b260228d5c9d8f0e945d14ec581ee0612761c41511b53b06092808a9b5b36b420d80d89a1f004c6874ebf8042142c1d04ebd8ab222d2398c7310f391dee276852681371dec384809a9d771bec3748d689d7335a46038d629d6f0eac5d14eb587f228ca759c04117ed30ae1328c2b01153ac617782c29d5f04e40474ead826a0e0c19e4eab842206ac0ea4ea98156040c06e476f8ede022a753c26101393a9628284ff0c5d3a8e7208d629d43130c74fc3e707f93a761f483e71779387e1e28e1e994b19ec2bc8ca49d37079428cc4eb0a313a661f485e107f93a5e3058e9587b21012749c7c70d413a4602c8d0719813a3e1ed87949d1b049c26284611a713a2e2f7857b07fa1e363c6858c9bdb11843ad8bff098a36d40aa804f1bd93a26051819f00c2018c6534e8788163a1607884329d07140c2d44d8780ee0e7c0748c968ee7120c6c387729d030f6426d860f080139fe0ae87b89cfb1a4c2d44db987b636c2033c0671b7139ee675852e9a6300ac00c80dc93b3012c69881dc93ab276422b89d49c43388415b4a3394660ecc5d64e7987220f5273bc065073d39d607484349ce70b6416881169ce32234440843f110537260098dc893a3012c06e89cf8056076a465c0fb10c911062af83a087f72a5455284f7154503461ef8143012d030606880c100610c761fd88ca862f10cc2204313863a))) (q (ReplayFast.packedGroup 6 0x2394476831911f9381e7038b1a877f0efc2424f91834a00fc8214f8984ce15f43d94f8387ba370a4c3c4331ced1d4616f83110ea21d324bec987063225f27a2c0ff10bd3abe08b80d6835f01941c880831cee0e846478521035d368e2808da29abf0ecc6af4e55801a395272dc3b3142137662ef8ca89b9b1a1c6bc417f8df21c5c0bf4d798dce1b8c32e86ad05b905fe757817e89df13bc2944d5f876228c23bdc3b71755142e2808e5a847308e43bd850b03b130261788fc687df30241d483ee981302a4603c3a514550fbe05483ee927b0ba4103472389b624ba2c1c41510c90fbe1d68a2a8153302405442718e461632054c27101522c52136c12b1ac635e437c4269807a0232054c0a900b230d4021805904d209b46ec8f83042902a602c80a91f261e64660826902ae357a054c0a900823a42054c0a907de3d3458940a98152160c5b183b116b9160e0548583206e160c054893d14f20e9c538493d8b0602a402c8c3504be3e441d38ad11676412460380868b07411c5398b3d15a604742c18e3304be40e22c1c0a90a5b2e6c1d58baa87df1624054811900b224f41138f890f32330412f82970b060fbc072852c927b02a449e8dcd1e8a40de719825f07623e4653c8ad916c640dc5a14f45927a02a46e68da787620e945d0493d815209c43cc8cc104d224f46588e771f2214a4074862d086612ac30d8408927b369c03e452d84e21e64134852d162213dc2ef89ff1e8a24f428a80fb1675369e6608f6b05fa02a43cc825f07de09c4134852d0b12046481d43efa08e15e45b18a6516562b0c5ad85df023a0fbc28a808d1b4e170281dc61b162213dc2ef89c113fe150c5014f4595b22b4427b8f44a0630eac59d500194f20eac5384ff995b20eac5684f8f89ee40ea763cb9307562e2a6e6cbab14e62cf45ae8ad309ee047481d40a9845633cc0544c7d81d210da0c7cc9114e502a6054818f16163e3c0a245a3874a2e7a0a2c3a5161102a60548c7d14ca051430b903f14e6168c1c0822b0556097c6e645a3984a1cac3c587971ff213d42d14145a07e29cc2f085890c2e290c52f8a6d023e0512648c3a514e131f681f80a9208e31f45ae8ad3207e15e459e811d011a1bec3748d7d0f3131f6054904718fa02a430b8ae90bc215e408e808719221bec27a87790b4531f655e84d30112257e63e8e988b4708ac03e85e1206240042b74145828a096c4af40a98b46063c7c78ec70456183403f80591f262ff413480a88b4740fc2d18adb175a2d1453d811d010e1be438b80fb09a605fc0a883a50f722e8a821c2b10371168e82182690b4541266e68b5a9edf0e9459d4247848e3dba823d045148600fc5325045807a00ec5614d798e5e35e2821c22b0c1a40c403e5041858601f27e1c14706793db60ab8fc281530164054818d05552ae61c484e503412ad655a812f157137667b68dd8a01f03940b44f83820601da2d1c22b0c1a016403c801b00fa3e0c1388083014603942d181131cee403a81fc79904d23d346608c0904e23e0c115861900fa1024072901d1a5e3fb473b8627207b12ac219503b8af2177c6485037a06e021a81cc08d206f301c6e6431d863a234281ace41011140ce12d82a28b470394306811305ee0bf415685750b2e168c1ea840d096210ca818c05901520aac072900585ee044a582cb0502462bc2157c21d1a1e075c6ac82af200940be10d820f05b93e2e43a853911113d8e09e837f048e1a6419e8f8b05923d8a816c2db05a6044a815c66d03ea0b72814c2d305a209fa813c22b0c1a091c7b14f5588d204dc7aa502589aa3082811c2471cf940861e78494955f0fa4557501f86a20aaa6bec25f1af916be34c83dd0b5d37d60aa8df49b97010c03c8dcb00f9407617e8112a0370b7413582ab20330d5c2eb501384b60a9a135c26b2025405e26d8408a02b0e04156501384de0b7279ac3d71e6940460d2823c8a3f018c28f4d6b8712185c6b5500f85fa34ba806c3890c360aa20c7c619198201fc0c78408a01712a42e950098f223fea803c21f1d91401607b80baa007017c03a500184be144c7e64fff8056006406f4ff386fe3fca7fec1a101ca06727f8c61b1fe93fbe30b851d1fe224d47f782169ff715e42f0858e9ff315e42f0858c9fef099c3d9c7b301113fc630b8ff09feb139c2044d9381121bec37986e917fe364c6f44927820e249a7f9c23f055932960978ca49fe314746508573126a01a432e82dd1fdf09bc35585d89fdb15d42b984ed0a1d3fae1e184068dff0f5c27086fe9fd3010c7f3c0590f3203be0778cc0990b0f5c2708c849ba70f5c26a8dd29f8701647df80451b563f0a6eac43b1ba93f9602c8c029fc71a743704fe1815605a27efc7791d193f761ca81ad00613f6e2a7899e9fb31f0434f4fcd87d23f327ebcc7d1c493f5617682dc849701241254fd380ca0e847e8ce3303ee39327e7c0ad083517362e685d10ad93f362bc85c0861b30ec1864eaf82a21ee2125c24b1d5d3f2e131857d034a35c27e4c3a10f7214840ad81571b2334cc6c84fc79e4a0b1c32884909f8b131c4854fc381060e4471987b902b6325433681f71f83323c1d14fbf808a043465c4fbd83d608c27ddc40b0452035a7d8c5e31f613ee60158756989303ec62447378e2e1cda7dbc525074524e664780df01b20bc449c4fb58f76) (q (ReplayFast.packedGroup 6 0x264e1788eff1ef2264c72c49b39bb61ada4c9c29f132627742ac89b29327154445348298586033c06582f11ef23bfc05f8f250f120cac16286251382107c0f9853f053e023c4c9882913a614d42a789b493a727844b0831b13a520a61c4829f0a621b6c3088491172a13dc5948b5914c6049441449938a7e233614f88cc83e707cc4c949c185ae0f0c1e583cd092a2704150829b042a169c6208a0310560e4450d8d190fa1280e1c881971fd611124e0c02f004627040fd82990a7d270601183910a6207dc29389c10c0e01e422249c1879a0f0c2d38c41202514fe4e08be3140614fc500499585e20e4403386b6932707e435b494788fa11ec47f434d85d20d324a1c943128e264c251899c928f127c24e8994928725144a1849b128d374e03180a2999b133445888dd050a242c44288ff0da211f423c4c71817e033c79286b70fe61fbc683843b0fe111e6447890308f22432619cc3316fe17845ba4c338bde178c5d749079202241c21f8918905325744b1847712b51d0e6e88f788d6f033c7a0441f83da107a351c0491c9517160aa8dc11e9e3b3226ac4d508d2057479a8ee1199a1adc6e9458187d63d0c72944898e5637c413180111bd111660aa882681a7071461940c1911a030444386350a9a1962060c88d0b02034c43d89f70d46122429887d10f9e194c223845f08b215642a0888310ae221443a8889081620a463881bf1eae13b4253839b0b8a0f540608f2e8d472234069887b13ee1a8c2ac88748d472234069887b13ee160424485310ca6117c2a0885711120be40f78f5709da1d0c11840d3911a034c35187c1911a12262298880883f07a401840d38caa22340e588750f8219643198637111e2204069844708b2220c442840b0912107a3e0c55911191606446888b0f8221d42c0855510f6196431b88811bc61a8e51a86a29bc7074443b47c1911a1f0443d855313ed1f0616485530cb218dc44080d381a61a8e22f8856869b16e41a686590f821a8a67ec4db19f9308e0418c2296af0f1c70e40618f72028c03084368c7318e44fb8de30f512ce601c806e8c4713dc5d945878c46161a594cb3909ee2ca250dcb9509ee286c1d78b5693ff42745a146298c5a18a4239453f8a7e270a4e0d09f13fe270429a89c493ff153c2a189fea13f155429d8547137d42765a284f71655426e2b08c6aa13316cc5f250979cd628c284acc8f00620e6c0798436a12701ac08b501f860a0d6480f509187b64232847c5b71781423630d8404a11706cc5b14f5387b63d4a844c2d705a208ba843c25517ed05660ac815f1f4137b61fa81251bd942160aa8ecc9e530f6c6924755862a0db43aa8f2893df27bc18150838a9e06cc7d64c3385de3c5a2e8c5d11865383e17782dc98cf18e463389f69b6b36d47078e9e9f3307fc1028b62959f049408e8ace98f70f7463d451f8426147a5ecc5ef17b124ee0b88f9886df0d041b744ff87ee24ea279c4ff09e542061ed8f3ca0471844811507f8c923e527c2c2431f09326e0338c9a8187012c0614e2399620f6c02084050abe35726f6cded01361bcc711507d898e2e427e6c5e11f993d6e26d8b909bff017c6ff43f38af20fcc7ad507b874a2e2a83cc25f1ad541268248ee2a0ef017c60150758d561b8a6d1c4fd1b4513ce0d6852309e541ce2bc8759181d142631685088e53179c3944e5198c609d26f5c5791ca132be2f38265195d209e1fb8dea873b0e7449a8826a0e318547fa50658512229a798ccc100b23cc2699c4e7052e1022626c415120127e62f689fa852f27e414b906500e234cc8288c4c9f7b2b1c20a8b769a6727e414b81eb0c0609da4fcc9f9008a01e402c8ff1189b180c13c49f98c2a34cc8388dab1f7a419408385dd07ae0f6c12f89f920ce3fc4626841516be2ecc6578b76989b2b645618caf158d27e61eb841d189a0f6408c8b1320e60f6c4fc85dd1ff2186c3019074a0e72d7c8398bb293f329e45328e6113f141d60958af915222bd45888b15040230aa838cfbd07ae4194083841d1a660f641ed8b130c2a313408c8ff920da10548388bb916c241ce27b89f8a0e31054260826d13ea41be7308a64a0db2e741d58bb2a0d70d7c73649f9937a15144fc4fbda0ca043430a8fbca0d3414413b506794ea105452150658c06418c03e829719ed418e1a9835f033d418631682289a6734cc7f88cb104f2172c7fa4d33996207dc02f839f1b5633048288157086618b45fe807d1a6638fc7fa505f962613dc53249db93b615044ee4edd9dba02727dec2971f793b362648ecc9b7f04846df4ddf80ae377a2e7c19300ed13be2e781f709dd31ee3488c7a9b2709846c9505d84a203422cec59d0809416e09f8c40a0b315e42f18d22a0af178c58d4d6189be35826fbc46f08e20f3c35485f71cba16ac2e9868b1bed41563498e5ca0a717a41f483fc89e307cc278852a8b0315544fb40e781ca039c05144f38b0213ca79bcf370e01414661a835f0145413e1ee86911cb941360998db081db103c07680b0915f22dc45782871151412e1e383c506ae0d4433a50498a263a32821c005182d40fe121821f0a06075a81dc3e11885389e2bf83dd1c4d40e621487f0a06f14ec2aa88b4854709fc1514729982e098c394828c9f8f12cc1cf4f9380e601c4018486981fe21a247ec5f1195d23b65fd8f9a91cb) (ReplayFast.packedGroup 6 0x25c19580190db20d320a9c1e305d23c043d387c30e8a3c3c718815304c62b921a6cf250f810d2e7928019012e0cac4ad834b0db211344ae434b9e4a006404b832b12b6114c4b0432b83223c5204bc495012e0cac0cb8c3d18110cae04b8c3d1bf9025e00c8fd506aa0cfc40d89150f123c94178832b0ca20ccc78b81b11b5e1a6c36986cd0da21984448834d07a6025c4a08967132226344c589490696078c17482850aaa3be43e3434d933a25a44c48999132e252c31b85b91fb20d32448c2f11e2e012419980d3011d0d362aa8f00812f0cac36886cd0da63f5400c8355103624541788f17066601240478df301a6223431b88791122025c4458875110e151c1a646b7889e2232195c019194e0a644bf832b019e3c9404786b7038a3bfc3e046b785e237cc14c8f251102223c5888b0d08ee221436d86d90ae918961788ca7022d15464a68557133d14de2a4855112a108e611c8624865714c41788ca70532006400e874706563de4118848e865714c44bf8747194e0a641788019065637cc0e2848f90ea15642a889a086571adc14cc0cb0291043e298852b0a6d025e4428873093e224200cc48f003a065c36986db0236206c48a8f2505e208d414c8081123a0f341e3832b012e004c00c810e86573c94247801d032e1b4c08d891d10520f1c178891510361b6c14c832b18820b0a48ec2f11e4a007448a881b091e065c36d86d30532046c7ea8981130637cc4d9891d134526ce1f085a693030bc4792801d122a206c24781970db61b4c14c89811307046c4c18049011d260e35b82c293030bc4792801d122a206c24781970db61b4c14c8fd51302260c195c2f11be6123c0cb86db0db2071419549838b1209524c0c11b123b0f7c6d88e728533046c52688290bae0a646cb8df307ba16b2247c11b1036245400e8f25123a2604526849116ae1a4436885d70533096414c89831366123c525812315c926ce52d812315e5260e5b88b07091f178c13189ca87a30f241e8848e9303046c48e8f25130212444c149a3964e2e540938af0932b131c5a446b7819e023a209c2c1017e033c35b8fdd07960f34683841293072bfc4c18b0c930325fc61e891d0da21b344c0897e9307049c574498182360bc4067808f1be6034c195ce590aea0caa4bfc91d1bf9251e26185808973046c60482c3119a08d41208097038200c41e584b8923b0dec7ea490f8236251c23c490996e204bc5254905889e2472466c3c50971229618d8b00893b233424e88a50936227240ecb231721127624e849f1211206e1a98fd4902f028c13a410f85e21adc01882c3008a043a300c35303ea3f5211ac2f1017e08d21d4c3a9104115160348fb687a725fc4c1844f13010ea640d844f10390a8630d8406853f06ac0ec4299960a2962120c3d3121d085604083d3160100763c48f25042a2414644801d053e1b5c3e086d1102d00761c482f1120a0b1c067821505320b146448241054200742a28b930c1a18045368b8d0752357483d4545853e18642a2887687532e541d48a23006a2e5c54c83ef87ee15e47fb43a99c660fbc5c683a917150fbe1f78a249327293443b4905842a19544828993019e0a7c065808f10ee0e24526499385420a7c17882c31a1e352408a490f971e29b40958acc920b195410a82a1053e0bc448282c317d6302468781971a92043a482cf250ca2085406586db092120a61e39020902f235418d88c2842b20a432a88170586032c325801d120a102410a83771b36243c4a7cd5f1755243e10b8574920b065c10ac81705860bc408b8379042a372a40bc8290c96007440b8b1090530e241788829022d205e10f85750ae6074440b48cd921e2414251889e90530bc416388290589205e40b82a6905308741bc8dca8a8b295c581812315dd14fe28185748a7b0e6c209432b96060cac577451194622e841d48baa8657049c592401d8a621d1c00e41fb8a8a14f42a08559138900760fd853f003a264a11cc5410ab2253a00ec32b003a14c427689a31a9208e41bb8e72847300747928531119a0cac27682f10caa0b1c0e981c310520a7c0fd853f0a22265411c85fb0a0d14462ac8510934707e47ea852b06ee017c73949938a823af2466c6db1051104e20986750c5d0cae414832b119924561ab8fd4905320a400e853f054e0cac0e88e6503f520a60fd853f0532205c41485550a86245a414d037116d205e1a981f71fa9151629e8a050a8a27220fdc1fb11a518964a98545134507ee29f801d03a207ea29fc01d043a36cc00e81cb05420cac178837717da2452195c2f106560a8429f837717da264a29fc32b003a08746d9449581962faa1e9c3d318c228f21e9c12915690cae2a8854d117108d61638627016107ee14f8e58803b3c9417882c31ef23bfc19580cb046a007401383c907a21fdc24a83d30c4a205c29f8f2705320ddc0fd8cd08c4b0f4c11a82f11ef21fdc77f82a113250f4e792832b046a0f2416180cb07a212541788f790fee0f4c16286251dfe14c441482a1052a2fb480c8be09053032c79288171e4e065c2a88510902f20842a78816846b20a411a4537936614dc2a8854d138d26ce4d985410a8a270a4d9c9bf0ab228024c9c5370a921534502423585e20b143128eff1ef20b0c2988993053608d44ed85370a9a277a11ac2f1046a01c429583911365)))) (q (q (ReplayFast.packedGroup 6 0xbb417a81da85c70b8c63347118d061a2c671470f85ae0b4411b44b189623a1237ec1e3050a24f236cc1e70b7a2f72161c0cb05851b461338c048d8b15e41f582670f66001400082151bd1154e2bc85528d6f303c3c5879317fe1bf460e8001011114fe365853e8cfb130c751463d96e212be0ff863c883310342578472882f0bd40f5822e879f0f3c20c84168ceb179c1028ede8cdb41440b4406980d214941d0466784c63b2a325c51d073911fe23f878e8c7b178c76f46258bde01522dcc3db183115ce73481128ae315ec691455987021b7a2a9c5df1c19153e82180888a9b19ec3b9453d8afe13a4288c5f719cd11ee43a888b051221fa1a2c2e702e60d120bdc17b08f6354471744fb86be3e7a159c63f063e0aca275c01906520b6c1618cd119bd13163258f0281e703cc6f344b98c921082105c6430366388410542af8e1a13d415744958456357210cc21900ba016c6c8421980ee01e410c8bfc891f0e246b0447d84ce11e601e87b2888b144c7e6441381fe21ba1e0c8470781101e29d880087a335a45fd86ec86eb1ed465d434d898a129214bc799052e100a1a5ccbb17f2303a19fcee50dd21c1c5ef431b87b63b5a181c26507ee3b72164c335034101561f4878b0eba1e4c39d8bff04ca13fc60e809f051e3ba41a38e55094201543338e92853f0fa45ff826509fe307404f828f1dd2198c1a38e5509420154749423989d61e143ba84fa842b2fec733421391d60c4447b41d384c223b46a9411783a60b2403c401980320e0c00c82f11f2e045a0fdc1fb12a6155c4d241fb8ab2154c4a841f9872a0f34286850f0c1207b208bca35022d07ce33a8ce283db0f0c2d6850e83d319542874131956204c452940cf808a033a0c6c5811545054e2228510826329240908a3c80e300ec038411780320ca408b88d308a6231a08bc01905e21d1c1c183750226045c7ea82191b95033e108829e812f0f6420140718256358c38780ba803b18242d44019803a0bc400c82d70716065c03880970586084408a40979e4a07a40f680cf017e025c09880310fe6200c22787ec826300a463840979dfe084c3a3407185e2007400c82d7071606440c681971e4a01c404b8f1718be1aec0d580cf017e04c40a98afd093a0854683806903e5054e4668c411eaa242457d413185ae0e2c0c6819103561b4436686bb032e04c40a981f300ce07e42ec8215199631f411c8edb1c8615cc0fd8bcf17b2241a11cc81d1df6232210ac49918fa12720f9c7f30062020462d880b07a21f4c24f881c82a720043ef82850fb104c616b81f518e61fcc33687ef089e201204bc07105e2007400c82d7071606440cb87891e4a124404b864b1dfe1b0436b82c70262054c10a890f03e508560d582d703ea31cc20941f3914a22b4479828511ad054e00e8af882630bc400e801905ae0e2c0c881971e4a1244098847915f504c61788019012e192c1638eff03561b5c45d80bf019e2024403891b00620a1430088e0812f025c098878911ea0bc400e801905ae0e2c0cb8789089e23c2098c09705e2007400c82d70716065c038818d03e611f431e831b0cca054c3de87b70f7e1eac3a5871102620b1c32a82150472113c4d58f21136108e600e82f100320b5c1c5818d114508561a48302826305c4059813083e70bc400e801905ae0e2c0cb890d120a025e792890305e2007400c82d7071606440cb8f25092223fc03887891e4a11ec04b88a513d9025e038847b05e2007400c82d7071606340cb87891e4a18cc04b82390a9e150c2aa81f306362dc4100820516b2289c6708045020e0b1c10a86270caa24c44fd86c5097107ce79282f1106e20d44f489eb0caa07cc163432b893e0d3c787423988f618cc78087a90efa23bc0a9c31b1e55025e4d489b906920c6c33289ef1e5501c6038801d00320bc416b838b0322065c792833f110901c6178801d00320b5c1c581910f123c943258eff0d821b5c36682c70e8e01c42b78df310ed01c60d581f90db100660a985310e8e054c04b832b046a006448a801d0f123c94178834b00e20d341e483c3078a0f1c298848f047219543a18c4f09da14f2038c53105e208c4622807300e2072c0de84070a9a208c4108030880f207c3fb8030869b054c04b832b0032123c17886551be60d2c0a98531012e0cac00c82390f463974618415382a61b341a643d3919a101a1d4c5b91c790d360a9834b8da60d2c04b832b00323c94442844f11010d2e00c80970656223219fc6b71101054e24a8f250f12245440d8fd5067e0d5400c809706560bc41a58df3069a0f4c00e862512fe0ea408382c504ba18c436e86090c1e08c424885710e8a19f44a08991131a054c4a44745928a26644a58153133919f623b8b4b09a62f2a2b8c98f1336113c4d343a99e4a070419583a90826017c36e81c506560bc46f983550cfa15c425d8bb90c1209622b8c3551cea31f4316840d19d614bc2b88b108cfb126463e8942892b0d34178834b1be6025c19580191faa0d5440d8915003a3c9477f81cf038a329c36b8747022e357433e8c7d1286125233ec355097639d4316840d1cf615ba24ac491092a19f45e246d98f9e104a33ec409074a2f2224ac40916f233345d443d392ce24fc4b2897312e225ac4b486410cca127c23b8f0f089e1f144b7877d0cfa162c36b896c869b) (q (ReplayFast.packedGroup 6 0x17cc22386e70fe6250c2ea87fb06ba16dc3f38b8117120c542618b7109222e1a223c39307221afc2188805088e1fc222fc22902a60e445978b3308be3fac429903888bf054c5988391074a2cba224c4db1fd508a64048565072a0e4463683930452128c27084db08621b54224845f100a1b6c22384531076210c41e85411282107441980b3063e0b8a22fc01b00460e4403b8813102a150484b444988be112442244bd85aa0b6c11b44a391ee08a221cc83f0872115c22888488873204428f8814874f0e4c1c880f108710e661ac8816845315a42b28395072231b434e83cd0036008c1c887fb120601dc11486990bb61f7c2de8bc1174a0e9c5d742298ff61a741c983910faa12f411487f10732128c5cf43298786006c0488907065105f6017801b004600b40be4569901a1b0c35e85fc82fb1fac3f9817d0f9915962b485650c631b6c2fec02f0036008c01687b68acb17f40a980230aca30d48288cf68acb1fac32385fd0c1215942b48531072a0e446368153005e006c011802d10121fec40287f90c620b9c32c87a70f0609e43ef86d9101a1b0c3dbc4430fe51e961c983910f49191e2b485310fba07143f588090fc606c47d688048a0f0f341e183950f6e191c0e485ad0a0d20ae417882b105917ce2738fea82a7054c4aa822b1212243a2b5c53110020e541c887f90ad6162c29785b30be5242648481ce92ab054c48483c312aa1014481495587220e540a98c6b0ff62424400821d12aa14ec29988050f6e1fe24aac15307220e54635890912aa0a4c3ee49558ff620041e687df0baa423a484c29d0fb9054e1e181530c2e242448ec405121d054e00d80230722054c1e1908c8c630e54318863b0c66143c427480f86121b7a3dbc395123908d611a8fe68dfb08d474841f386ae07ca28fc44f101d12c605487b6892304f4248448f8aaa1bf214bc605091d08d6798829681c7038c11a427384e6147a206c40d0961252e1e28df69293359c7f44943872a0e4484d44238726192421141e783ce1f7a1a8c4ab02d107ce1e683cb06a207ca4a0c3930f4124fe05182788837193c1c9841a8ac70e5432385630a0d214e1c9839110a524f619a87dc92730d4c80c482b8b1620aa3a5c74b149d0b360c88074841b0e541c885cb17c9082610682cd041124c61d28b7292470f341e185690ace169a475c8eb04ce098c54b4853895210c2425c8530a8e212a159c2df0565150e2a187d8923b191c286415380f2054a48ac391043a054a487c391121e0e44737490f980e28a2486c1451615117657f812f16190fc61f8823a88870e4c1c8880508ba110c3e68e750fe1150e2a188048aaf155c5fa44bd8796341c25e45b583de14ba245c7fb0b6a2032066c48b019a1072484c023003601e2483c3c30036024c1968090920b1f8c18887e692070e440a948418272392a41fc83f1082203e1c9839108ba110c4078e75107923de1e18402839f0f0c20241c18382073c01848f592fa0c4418f898491e3036c7e780d691230f643078cd88e971d2c55b48079122201c0918127023e291a477c4711d4923b61db8a2a91d72dfc1308aa691c34194468452985ae1aac29448d78bc60c0c132800118591a6617c869891931d2c52548ad8cc638d2452c3670bba0a2445740558bc601547fd48919576201c51f812d14c121be337869a908f248c228845d13ad201e4238acf100e29ba423cabb14b920de6c18088882f0bdc1a984fb05ba03a425e4295852a105a41ac0f1207920a617c8e691f260452069c33101a5208e1928c789043071475843298322337a14dc2f505360e2a176c2ed06520e2a40fc3e71dd9207603383a2802b009400a80d6816b2adc05a8a4e903707dc16e480b8ba607dc2eb48078242049c52044f189e214ac1ca80308fdb15fc2fa85d28c472ed43118b5e847709846c9857b000a000411d8bfb1d4d1ef682f8a788f6f1e640f58f4a8f470c644aa47758df63892390c693057e0934756469983d613ea1e7c3cf105116fe6508d7b002624e225cc4cd09270fac81a40b58eea02d4508449189ca3c1a1adc649186e068208bce391fa502d63d18b0b0e9604a405a869515fd02d608d80b302520474574874b016a12e405485bf09ca2ae40ce810d02a22c4c57f8a9107d6124c1e2835b1de233845fe811715820ce411f83011bc22bd43749010822f124451a823f022e033a1adc19d015241ac7368d6b06b60d8c19c87470dc1124e2488c81092639b4235835b0f420ce22dfc37f15fd12e657f86111ec502d657c80b50e960474574803b025202cc25c84fc8a03390471244b99626022437d87790bde13941d28b0915fe38e402f8e630d2a0e0c58a8cb1073e0fa42bc851309723f8c2df41b98706358205ac12915fe0474574874b00762be405a86991ee62c3c0dc84fd87622c420dcc3dd03722c542638e0b20a506e62fa8e2c816b0474574874b0d320f7401d824d01122bd437d86f3034a1c843748bff182e2c542bf83b1162238e42fa8b090b4e354c27a84fd0a022a440dc8d351b5202d4611810d0f991e8e09587a316190a5e14b84088f6b2ffc2bc8749001a30723d1c11d09c62ba23c7cb090f130eac588478584c230ba3bac74b0766047457484e316151dce1db8b108ebb0eb4584474b82562c3200ec693003905b616a82d102d91d1609f8ed48e87) (ReplayFast.packedGroup 6 0x3543f580cd00360f0c077809301220cd414087950b6217f477f86b50c8a1b243f1880d10de1a6c7f58801068e1f9c330829881df035406683950726054c14087eb0bfa191436486b51fd6200440683470c5e1c4434386610cde1f9c14c87e305e60b140be82ad01de07a60f487f882fb087c48a40ef872603342fe8645072a0a043648feb0d0e1c4435a880d01aa1fac400862f0cc20d1c33787e705321f8c17982c5036200bc016801b00461fcc07786a10f9231443e387250fb20aac172854b17d20dc410387d502fa078427d429986221d345c68b950e9e178478442958bde1c445ca4287819a1f9c4008327050e1f7a0bdc347068220e20a9c153019a24f43ee80cd0e2209620a9c0cd02f6054c32786450871054e06a817b034203343e8839507261a1c0a9862e841b03543f541cf8c6a14d432c417b819a00bc00d8023005a1fcc683841b0fe210ec3f741538d0a2932014c395072200a429340ef852a073a06ac0cd005e006c011802d0da61b343db40cd819a006c011807905da0bac07780cd02a600bc00d8023005a1f6440483290fbe08343fd82990daa1af436b85630fe620343f587f905ca18ec3ee82e90f8e1e1c64985b301aa0c8418a836d0fa1035617487c50efa1cf4331817b01aa1f42174c32b06463c6206ac68117e211d43f784230166035415a87e2853303bc06687d910120a64017801b004600b440282e90c6619643d88c5106721fac1ae87d106420d143ea87a50fe21edc19086330cb21ec462887a90efa0e4c361880d0cc622b4717868108961fbc09087cd05c61e843f1435d819a1f64175829901de202419487df06721fac3ee88050c660ba432c87a70f86054c01184430fea1b0c4068663068e1a7c2d9835d062a0db63f38823127d0d763fa86c3101a0ca43ef820d0ff618cc17486590f4e1f0c33183470d3e16ec78c87dd0f6231443d4877d0bba0e3471786810cfe367c3c58761181e3a7c84187e3065e2e3430a8b92867318c40774329805e006c011802d05061fac36d86d70f6d0c8e14a87d485330bb40778395072214c414c89030ff6180c29342ed81de1824307890285d703bc0a983950722243c30a860f0c06149c3fd8b7b053303343ec80ef0a72150c2b187f8852b126424d83a70fe107a60e881e88453178453541ed8fb21f8c0d987f8839f127c3ea4029879a006c0148023005a0e4440584f10ba504e63ec880105121faa077c0cd00360f0c0118079123903361148809039e03343ee81c905d9033606681cf0b12054c077825d0fb903be06681cf0b12054c1e1801b04aa024a066c0ef019a0a540a983530036008c1b6807681df073c404822901de0d7417640ef853208a437380ef019a1b7c1b081ed03d6054c01183390316205a077c0ef05aa0a640f68337019a08a436f83610dce073c2c481eb02a6008c13a80a3095a04e214cc1cf0b12054c1e587dc81df03340f58153045e08a406686df06c207ac0a98275019a006c01180ee83db08a40e781ed05320cbc2c481c502a60f0c00d832883d30e540f441ed879a0e5441581cb0caa07b214cc2ef039e162406681eb02a60f0c00d8023038a2084117825d209a30f4048829900ed073e0a98229079a0f0c19185a706ba0bac06686df06c216b40e7801b0726008c67b86a518d23044693432385d6073c06681eb0452054c0118323087e0b5416882fb05de1b7c3738817095a1f7409cc1530796095c19c813902d110fe3ee80cd03d6054c0e7822f06460f0c00d802304ae024409f813900ee325c16c836c87970f0c00d83250653024412b4323839e054c12a87dc85d703340f58153039e0bd41188531052a0d4c4048229079a0f0c00d802305d616b4491880500ee13ac3f18329061e0c8c31c86650fcd0ca61a9801b004601dc194825285d70a541a9801b00460bac194807685d7095c3ee41cf839e07243ee41cf9012033411483950722073c175894317ce1b7a175c1b110021fac3fc87fb0c7627c43c086eb05661f8c0e287dc839f0f3411483c30b4e073c0a982eb16fa2f0c7d58bac85d703340e781eb04520e541c883cb05d614aa1e5c3cd005e006c011802d0ba61b0436387b686db07ac0118699102d0bae112890e839f08a40e741f983f20bac42a42ed8ff2162c40042eb83f2214429a884c83f3212c299853b109d07ce33481979fb227da066c229079a03342eb834302a6202440687df10021fec64587c70f0e1eac79187f906ba1b7c36e88050c6614ec32c89f705d61f8c3e681cb0caa065c0fc81f305d90d762b38506819b033436386c10bf90d0e1ca83910b690336404822902a60f34017801b004600b43f587df10020a1c22380cd0686250c35f85d50ff63fac3f985b71702132c5c443438fbe20041438343079a0e541c888050c660b9c1ae85d503de14ac298855b0cb21e7c2b5435d85ce18cc1ae87e7062a1d541b687f90ea63d5c3d587fb0a761962066c7eb04520e5400d839300461aa435384490c5e0f2c35f84ad095220143ea87f1121e05cc03b87d1019a10fc3f7444782a61f7c3f5822910020a1c40483950726111c35486a70c5e0f2c26f8b2c87971fac1148801050e054c1e583c3005e006c011802d0dce1fcc4a186490ff612343f785b708ee2e1a223c7df0fd608a440082870046054c1e683cb078600bc00d802d08be))) (q (ReplayFast.packedGroup 6 0x7d604083e11b8615fc6aa85f503e90c1e1848f0d060d11ce0af86b1097507d628e841903ea124220cc51d0fda0e8c338841884a73fbc10b808107c2370c2bf85fb049216ac25a8472842f085c2dd8b5c842f085c2dd8584848f01a424842178bb2094c2de82170bea15fc28e8c631aaa01a413a42178bea15fc28e8c63194224d40338217048d094e2dd85bd0bea15fc28e8d550a9e17642ed8b7504a607fc515425384a612440f588a68bb73fbc2de45d58baa23022ecc92d0b7917564618311118916f62dd854f145616ec3bd450b8afe0f74176850b078516ee2a783b30b7628722abc03d0aad16ee1d883b30b7a16ec01e85b70a9e282c1f58a311aaa097c04486f317fe3284027809c8ba7153c6af45bd8b6e153c4968d5e8b770ecc2a78a088b6f153c24d83b3145116d633680a28b630ec45bd45af81522be22b5c6f90e5e1c5c379875b024a05541fa856b1f0d16b60aa812719e23ce4389459980d2304a2c6c3b11771155e0d284930a92155a2c5c3b11685161624d8b9a883f107c145457389362dca0c0c369030115ae6ea834c8ad30ec45c9456784021e122a7c54f1615159671c85408ac7151416e455b96c219f4561454f921a150e71c84fc8a830ec4551453587622eca299c26d158514ae71c8527876229e228fcb9b07622e8228bc4c7092514460a682410f9d141e1d88b6289e30f9c1f58aa889d709bc1bb82a8888f137c2bf85f719ce1aa422381f720c609d225ac57f12960bb20dcc5f70d2606e2198c331046112b65fe807e894b1c5c76644a382aa2ba21e5c03d0795127e091867287973674044436d87960db224dc3a5161512661f6842909821292239cf750c5211cc313850c892339442ea448f92a225342a38952891710440584481883a419c4404471833a068434c82a888c71bd4395854e88bf049408e8ae2889741a461a4449849a16ba223c57f0bee174a21fc24d087d0f0e1ee85f70785005e00b89ce888738dc708443f8bee39f2001c2b10252000a21cc4e51f89108e34186de877f31d4667867b1a4604b41df441f83fa0a24762807a883715fc2884407883a10544404143828636c21eac4d11edd024602083e11ea2052404843cf86c637ea1e6c02100b618040ea43cb88e21614176401d849a00720cbc463032d0f0e2bf8d94877b0da462443a9808202040b18c3d00b21e6413b8cf705a607c419c8074874f16641e742298bde08a21cad01d1a5d0e4e54a80a916a50e46230875f1be90e365ef82651c0d0dc61318de886db307c176435d8e563b921a3c23f2029070613782a705560dcc12d401b803607021a2c01b10510d0e00d8d808683006c81540f3803603ca19cc01b0ae50cc600d841e8657006c611432980364252193c01b1c4d0c8e00d8da28643006c6e842f3803619aa061c01b0185073600d81cc85db006c1ea42eb80362fba174c01b17b500c600d803084e315ec7cd8cdd04e10b9e35484e885cb09fc16d80191d550b163958d688567087405482430c1a140c70a82a7019e302a14cceb120810a565268d0c84e317ac5f9401180220ef413881b685271d8c3b0872b17fe305c0058c1c848b1c3400140d1848a0342143c0fd1579085623484b4841b04bc69c420784ce08546b441f98d0636620f9c103003107b61988f1683d3099c4fe41e78c0a376c2ec40bb8ca6345205ccea307721202001c0bb000602e20e7c01b06c240aa0cbc31f004505f62ef8b9282f70e0c37341538bda348209cc0a916e503be2bc86250b1903567b88fcc81a723ac7e640cd83fa235a02bc42900ad026e5ce83ad1459015e02b809a805f07ac2ea402d805a2f4c5c285e717ad00b60168b830bbe2e1a016c5e30bda2f52014c2d519f5008e31f82b313e619fa00dc01b019a0e541c986cf0d720834011851300520b9c01686511002203424583470e2218bc330869f0f8e1eac3ee81cf03d100b600d80cd0d72203401480230a26083400d80cd0d721b3c1a3802d0fba0a1c33488010fc6122c29d8196805b00a401180cd00361b3c01687e3005e1f1c3d5840713ed00be10683470052008c289801b019a1ae4367880109161f9c29d869f13ee187c3d387830fba145c19381e6805b08341a380290046144c00d80cd0d961b3c3f182e7072a0c443a68c590ea614c40fc873f0c9a14340d88f1a8053006c06686cb1009008e00d80cd0d96201401180cd00361b3c400402380461fec014802d041a006c06686b9072a0e4c40687e30fb20d1c4fb8f1d0f5e241439387dd0cde0c9c31787df0c9a07b4247402d805200b400d80cd0d721b3c1e6839507260d0c2eb86870fba08340668327052624145b8402d841a006c06686b90d9e035409c87dd06860a1c40687e30b660d040f940298036033435c820d0ca20e541c9862f0cde05ec330839100521e9c3e1880d07521a7c84c87de805303343288395072618bc342820d05ce196431b8c3b0fdd008e00d80cd0d721b3c29880290ff5006e066801b0d0a1a34671401b819a006c077802f004600b43f9815301a61b2422140d3805e00b400d80230fe60f0c0498091019a3fac0be87e30666034c03a890e82fb03543f58801019a006c1e1809301220cd410384430c8a05f2103c0cd00360f0c0498091066a0a1c1888295171905f606a87eb019a0e541c98b710c5e0c4433787e682a7) (q (ReplayFast.packedGroup 6 0x41d2052c1f5017615fc05282bd005e0e12052c1f5017615fc02580270b7603640528c8d00362742052c57f03ea02ec02580d9002a009c05287b904ea37ec18280ab015a035a06cc2d3035600bc0ed40d785ba109419040ad897a0c82055c1950d72031a052c1f5002a15fc05582bd00ce052c052839f1eee3c7c259880a814b02946c640ab804e16ec05d81f5015602b483f8545003502b601380bb015a057422340c78186031610b8b8c815b005405580c503ea02ec013818903160c142bf80ad097a00bc0b78c8300ca0ba418e85d5171902b60fa804b03b60bfc0d58322815707d405d8027009615fc06e89d1003e02ac056802f05a6031c13a816f1f8e37ea063ce7f130d030e4728213062a0c7c47140c18dce1a946cc40278296005200dcc8d1b92176200ac57f03ea13cc00a82c1004e006c056862f0d5e175c1a987470845006e0fa80150afe006c02f804b1aba06f40e28031079216aa00dc0270afe086c0fa8015058213cc060801b015a02fc31781990186412c2d3401b83ea00542bf802704360b0405d80c10e1e006c06b80c70331035e16c860103c5006e0fa80d700361fdc3eb87fd0a962c4206bc1f5058216a406180c7986e0c82061c19b0da60662060c0bb004e1c3c2bf821b18c607d400a82c109e6030405680bf149a18bc42b888b110e21d443986af0a96175c1a9887f08f605d459a40c1949a1f3c445888710ea152c14a801b0736220c21e88811e4a215c0368a14804f00540fa804b0afe0af401380c30182041c6b940c3857a019c160804b037a3e840e281031f4a16ac1e480ab0686176a013c1f5002a0af401380ab00d20b72013c0bb002a07d415e80c30afe16ec0178067009603642ec802700621fdc40187d70ffa151c6af87cb1471009e0fa82bd004d030e2bf80bb002a07d415e80c1005f12f40178236818307d400a82bd036216242d980c10156031c16e8a4d110207842928887111219047c584f881830af4033804b004a009e013854e804b00c452687ce802b07d402580bb002a03040948025171a2bac44588870a922eaa060c04b0e1e030a00ac0bb03ea15fc06b80c101ea12f40b88025171a012c27985890b7600543ab80db14a2007c01580ad0bb20c140ee81fb039a169432782f30c5d03d60fa804b03b616ec7dc40d781ae3e8402f804b01e9035e02581db005606ac06b8f9d1b7503060fa82090176314c06042098096030e6e481db1ffe1764190402583ea012c06180251abe04a60838757005604a20f1c3571bf504a608380db002a017c2bf8c63073e155419485a7078a3bc2012c0c305a20b5c16c81f50176012c09480250b5207747ff8555092d00960fa80bb0b12030c16c82d705a204a402f857f03c6012c0d881bb149a0e7c1048c8f004a1ac449b85d70c8a0d4c1ac802390f621f4447887f11ea199401142098f9e00c2012c57f004a323c35885d706a638dc25386df0b4a370a0f1c06b03ea012c05981b103b601d47ff8ef5149a123c43a887b110e0b8432182b704161d040f1872710f208241a9847a84370d8c1af85d68253012c11b81db00563aba061c1f5009604a406181dc825304a40fa804b0b761d5c01580ab03b63e846af41fb870e329c017cbed005d073647a897912ee25ec1b78974825307d402581290536030402f8fa101eb02ac6d681031efe03d2060c1f5016602ec0d88589149a222c43d888710fe190c16f82b70e821cf43bf87a913e222242928c8d018104a60fa804b03b6030e01581ab0096142c7ce8d5e8177030c13780ba8187053425a8b8d0252073426281f50bf6030c0e581fb175504a60948a83025a2912094c12f02522b82061c4c5048616a462e82410436123c5d540bb839a07d420c8d3d0bf6090c05d80c303963842061c5fb03ea0af403382431b160f2406181bd070b1d1c190ce59129d02ee2fd81f5039a0af403384190b76090c2c2804b09e603641c280bb06410e160fa82bd048616142f98d8a839b10642fd81f5048613ac20c84b5039a05340fa8b8d070a09041da4385848633941c243b584860c142e9438587120c4a0e6c1f50832090c2fd84f3009616142de83b50a0a16ec06e83850436073403380bb9dfa1a0c05d4385809603740ea82ad054e00841c281890bd50ed620c81f5048617ec2c285a9166e38ec0eb820f205e33444ec864f076a176a20cc14b083117f624881f485ef017c17b8dbc883312d45c68aeb083117ce1e4854e817702ec1cf45eb84d6176e7ca80f48bb341fc1cf45d392c61e8c4ab45bd8096161406b85bb80d233422dbc6a909be1b9225ac1f5096a16da2aac64f1f2909be2fd826f0d5637ea247c48f0b7615547ed45bb934a152c4d04217842e288a2dbc14b149a10622c2c04b003e00ac055902f03aa0af416e826b1a99153e0258d650a170b740338dad073d073610d8067039912d669e8d5e8923017c6de441983ea090c43b43cf9a623aa466d43b58bf60c8c13783ce86473ddc033839e84a70c8462e85a8842f0ed45c941f583ea094c2c241f5842e02040fa850b064507d610b83231fde07d2191c54f04a628ac2a783b7129d094e2a78253093628a47378253842e020412983e11b8611ac2e98323078507d60fa808107c2370c032841884a716dc2a78253042e12440fa8d5e8923153c10b808107c2370c03284191abd) (ReplayFast.packedGroup 6 0x2f7c4138ee90b82079474d8053069e0b3a0c9cfe50313095c4684025997e35bc6f7802502d105ae1b485710f261cec7854165876628ba094cdb50002124a079c3a51d3a2ef45cf846300ca1e5c7da40e788c61d8a06ec4630f2d03162be80c51dc9036e13c88de81b30ff43b08bff0ec61bd41328c2681af00f424940c58e62170a015c8470055009e45780c5114a009a062c8fb0506237a060c8f312360c6447440bb91f60c7c47440af87ca13c2052c5e3053d019e2bd8836802b126c00a8b08804f0a1446c402580b2028c8288083008a0b540738343037635ca00cc0170ead00560fa8015003217d42bf851d18c61fb42818d5509e61ae435a86bb0b9a030411181df085a207200cc0150a3a1fb435480150bea15fc0fa85030b4e0f24741851d0fda3e1463184f30d4a091c28e806504e60e8c64782e90ada197432d82dd085a18ba00ac019015a017c00a80250d121a5c0fa84f300cd009600a8019064e020c0128cc3042a059420d4025802a0f740fa89cd00320c9c0418c81088e061c661401980320294056805f002a07d42bf80250bee413c49c824d004d009600c80ad00be07d4022801509e60f0c8278505039234d41668c7a8033005434880af003207d40568045002a15fc2fb83c3209e037428281c903a200946a787d301ae1ff43f480c310061f5c3f087e506923c72012c015015a17dc0fa83c3209e072402284e50dc61aac01240af83ea00541ee857f1cf211b42358ea5078500660fa801509e615fc12684490a0a34d43ed8f82802b07d400a8019087d00ae4ea892480532c3c2518a90803307d400a824d00324152012c05f00d22ff403d401983ea141405680150afe0f241e2859b0b3e009405780190a7a1aa4405802b0cbe00a449c84170189006602f8045049a15fc05d8939003201da05dc05f008a3b240e585cf067902be012859f0b3607d4282802b0cbe3272052c0ad1a9607d2015c1f5002a02b401281b9008a017c2cf83e1049a0b4c16882211dd60ae468983371f860c341e74025802a00ac012838309d100960fa8505014a02b432f857f0b3600ac49c80450b3e0f2436e80250d4a06ac75282dd085a125a00cc10500323aac5fe40a5805607d417b80ac805707d405680450b3e166c1e283c90a0a0054052865f015e13a436f8721004a1a94355841d005606ac7528dc505b902be0fa8505014a197c2cd859f0dcd0296056805f03ea02947df84e8814b07d4056859f04420b4c16a804500be166c0c4807a80cf18bc215839e805f11bc47740258d4a1aac7528067006202bc2078562802b07d461f85f7002a07d428280ad008a035c012805f017615fc0178939004e02940828fa11d9102960fa805f008a01d40df8fa1029a0904288841d01e639c2017c015015a009405d80a5005d035e61b805f104a01d2052c14d01b204140fa804500be02940e481bf01ae0e7c1a2840f016102960fa850500be3efc163857f014a090406e847b06262dc2052c57f0b42029206cc1f500be01142bf8075039206fc0a680450332035c10d83431f4100be01281f5015a011400a80bb100e053c2fe802f044207240df80d7067100be20e847b005d035e1208818818b017c022807b073e06fc0798fa0804b02b401281f5017617dc02f857f1272351c013c0450716337c65c4025815a017c0fa8045002a141401381cb038601d46768c8901c60092055d07d1719009e056805f004e17dc0fa80ad008a005428288f1186e041c01485a1132500a637382e70dbd008e42d88d308ae231a00ac01503ea008c014805f01560be4108839f01d23cb46538029004600540fa80ab05f2017c1cf8f2d018a1a2c61b814d083a09043e040c58bee15fc2d385a91ac20f2464782e8815707d47648028814b090406e847b01562dc2017cfbd110100a601185f7017615fc01482f90e1e00ba014c015029a00542fb80d6804707d424880230afe17dc00a80bb0052029406c814d0189036635d8387101608da062c0a50052008c2bf85f70342066435c880b0bae02ec387857f0bee12f47078683002a07d41838c6f00ca036c06240a5814a00540a640a58052008c2fb80a503421b3409440a5804617dc36581288053008c34185f7002a02ec0fa81b10afe201c0a7888710ae222c014870f005e0bec17782f5111a21ec43f854702d60c44183887c805317dc44588870f9e1a2c279857f10ea152c052847b050a317c35d802910f221dc6e4880b06a6169413a836d0b6902965108b3501f22b22011c1f5092200540a680a50176005401181a103360dec1c380c780d20c8a052c0bb03ea17dc2d48069014a06ec0e281c7046e32343a186df0612031a052c5f70afe02ec00a802300d207d406b818b032a029419084c50d7e372406183990bad035e120894f0a6e1542011c1f50bee16a42bf8589100e053c443888b0046035c43a4023836207140e3870f053603640118c8d101d062637186e70d5633d2062c3130189036e04185a501b60ba2094c0150482123c4a740f581da00c206ec3091e1a0c1206dc48b0655035e2a5894e815b357c476894e815723d44ba897b062a25da00ac5f7002902962b48b8c804f35140a54015802a351c013401b820e400a00ac0bb014a1c3c1c280bb014a1c3c16882d703ea005402581db0056009c1bd8321003603740c9865f0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x4161d28a9a81b723ac06d40f3842e24c200cc2bf0031014e029810d01e604cc14181048267014c020810d07c2413407984df0276064c585410d81e6137c02980410266066c07980530266041602f84df008232c47278079021a04140f782311f42329c3568e3682672c2c029813b01e604cc26f80410327082c20e8931074a07445d285e90326242a0e8c21905b2057c6758cc708e5014e0e88b0b00a603cc49882830b610746079805316160744141852703a2014c00a8b0b03f203ca141c4df050507e602f84df1b5632c41cf842f085607e412ac541041a086e1d88bc083a32c2c1d28a71161603cc0298dab074a00540b7cba5041a2a6a029c05316fa014c12a8b0b01e629a46d58a9702de24c426f81d10b62125c658842f0a42329c6bc867718ee1bec8048b7e83a31b14565416f926238e42d840b9882a133405c4053961603cc0b78053074a2ed45d1805f08d23bc426c83b1073e0e841428bbe80a703cc26f8b0b0bde05bc6d583a500a629d45388a3b08d2017c77883b114f238e41d08a7d1de6148413289e717fa116c494405396160e9407984df02de09546d5805308d2086c02f8ef102b22a3c63b86fb0f220ec455184971c720e8421781d1154d0a16217842b0a42146c142421b9b56086a029c3a515aa2e7454f8c770df61bcc1d887390ef22ffc5d980531c722eda0e8c52103a10a166538cef15ce3b4210dca9b07d6086a12acaf9162603cc26f8b0b0bde041c436845b121505be07984df16160a141d28ba302de0952142c0f309be2c2c2f78255899a242a0acc3eb047504ce26f8107026606841c1815881eb0e7c75f80f48337357410c8cb10d5a0dec2b086e482b3137c0208c43020e04cc1e281a10336023c77883871ae6056412a4283892e32c4217842b03f3146c2908ca703f235e2123c20d175d006e021801a84470fc458b40f3804a005407983e11b624134020813b16162434120822315f22edc2f48fae844710741118af88483017c13c87b91c9a061c0f5807484472adc58a85e9189903ce5278b0b048e03cc10b8931004a0054585824701e6085c1d28ba5173e17a4120421780b23f22079cb0b0b62009410b824716160054111843901e5085e1238b0b004a16c400a8d67083a3a74111821712021ee40f190450e96222c7be818708a221b2139c3eb155d091e1238af884df16c45854247804a00541238aa1041a2ef2123cb0b004a00542638b1501ce414a120c0e7103d088e2f485f11781083613283f70afa118c3d987010419085e1d28b9f17422e7456885f10cf900960128af8839b2dec71c8b7e8313177c6524025804a2c4a0b7c5e90be22f0c71c8bbe804b009472d8b0a81bf04f42728695070606747fe86e306c605ba052c7390ef22ffc0294025839a037c09d818907be00940e680df02762c2c0528ae90996160454840df83122c2c0528217098e293c1d283e71ca61d8c37a80450116046c05a82bf01be125c5844221874a14ac538421b84762a6a10bcb0b0bde334a0c4c1cd1f52062458541a98352188210ac4a50e0908461129002839b02940e68bad1d6a2ed45d683e7074a2e8c1088aa5042a2d1410b8bbf037e38e453d8bc30bd23d1a10bc3b1175908565d683a517460844552805f176a3304828815707622efc0df8dff14f6084e1368ada84230e945d18bb509860ec45df8e391786414c3b08bff183a00343cd420d800230720e6c1cd1619082e1d2851e8413160454d41cd814a118458585ef07ce07320fdc1bf1c722a9a0f2c46107ea05540f241f582aa371a0f2cd7504c21c0404f41e39eda1ee20c4c5ef0311073675081cd0ec507760ee87b483c30fd411d41df80ca39347e88fc11ac9077627f84a1104d06de10084f7036d076e263850083a337ac33b8cee80c3375c03041cd8ffe37c20e2c5d10dbd05ee272813d070605ec1ad8e6281bf323c7dd80de833304bc3b7820c82f7139434a817a82db189c284416582aa1daa08bc16d1ed502be1df8700814b2ea42c68b7917762ea40528199015e04ec0b240af975202bc0b285a31c7229dc55081cd177902be5d483a5173e045c0b240a5977602bc0cc8ba902ca17bc2d1805f1c7235145de841d014a064e2268900815f2ea40e28ba902ca2eec5d480af022e064c55041cd91ae07f40e641939c72064c1128bbd14ee073613286b709ea15bc2898fcd0f2e1e7437a8709184d064e1f585ef0326299c5b58b6f01b3133406c41938bde064c13281c7150a389435b88d70df613d40fe8779088a15ba0e3c3eb0bde0ff402ac76500aa1d820c9ca8d17a2035e26680d6815f2ea42f783a514fe064c057823b155106665bc8199177506f658d8737077906665a08ba9039a06640e381bd03a230f42f7811110da03fc07d8a0e83a338e45de84d3014907362d18ba8833306645dd41cb84ca3f320e4cbd109a21602052ce990ec61d943b08c750e721de455080a51ff5071e0de8ba9038b0e945cf8165037f01043d641bd96f22eec5d48199037a06fc0e2816480ab015439c87790149071671c90770bde2d84468825d0d2a246c53b8e2503871bec3bc87390de62a840528bbc837f06f41d28aa9015e08ec53f41bd82ca0e945cf8a770bde38e40794199975217bc0cc41b9807a06ae2698492833313a44ca890a80a7178c2bc826507ee1adc46b8c1d09fe) (q (ReplayFast.packedGroup 6 0x396c077c19301dd00261ef8e5b033606fc6588513038e00240778a9906d2134c82987630ece31d438d8ffb189219dc15c8a8e81df17841f4826503961e743bc873b0e121d94147882702ee394a004c5e107d20f7c5958a9304ca03bc31281cb1ff61e5c3ce80550cee1c2c39d87091c0a394c1468c1d02360504226845b036a002405b8abc838f2d4c5968247152d066e1d28b731ede396c1d484d3038e2a6a0afce5b02be324483b821b020a066a0afc105045232440af8a7c8337038c65b8a6904c629e20afc3e91cb632c42898a650cce29a203ac21d008a01d4089823f043a02a416982d106fa0a8a082ce5b020a017c0af8081008230f424a80f482bf29f40718e5b015232dc51d8e990ec2099c0794105820a32441ef879481e72ffc61280f2820b396c054810504563244020819b1cb601e40278a91074a0882082ce5b015204140cd83a516b609c45d0413d952a397c54c40e39cb60fe402982c909b204ec071822b200e32c429084ad06ee057c0ce8cc5027a0d8481940e381c6396a165c2d91e090b2672d813b1921096e12d82ca852f18141bf82970b6e0b243478c3685930b2c1bf829709be0b22165c60507121aa426f8442858f18141a342c584f23eba160c2c11ad10a6e1428b6884c7414c3b287790bd20fa41318e8d1d1614e414d42c18e3e3e42138c26704e10afe76087b3000a363a15ec4d30b0107760ee881e8573050470241dd8eca1d843bc8bff03b908e663a872b0ef2069e606827b0c760dc474681a70472146215bc4ef05d90a161008284840f0fac333826f040d0a160d2872881bb0374142429b8bd232ac829428587d217a4824427385023e6411988b684df013c3dd40c584c63f2c06284a11b8d045613f82d9022a418a12ac141074e386a125c3d116a507a65ff81e8848f134c74c8245858a1d8a120c421073d088e79b809c8443081c5ad4037807200dc5614219968e081c595421785b63e8a105c5e516c507e623a88c9156500961fc85dd0049078e2be847c83b7311c63241c3848a1cb20c8c03d1d7602220b1c14710ed03ce7008e6681db178c82c82650f261cec58d40b98bc60e32048c05901060f840b187991b62024413b8cf71a3607c41754019826a0062034c0a518ed014e0348b7500a603cc05c40d9808a3e8403a405380a602e430480b900a603640768041050903b60348b7d0172036471c8b7f16ea2a5c3628a6881b301a42b940b984de01a605c80691fca02e403481e3041602e403481e30a5901a605c8069027603640c883a520ee03b4538419180d204ec5398a9d048e2a74034813b14e6036400a8e3904462c4a06ccb0b01b201a4071c13b0a4d036658582551616005458981590a81035e1f382728033041c00c40b980d204ec52780e3017238cc10b825f16162bd447e8b108173038c02980b901b2035c54a818f154d035e02980e30172036447580d70c1208345b388fd1781035e02980e300d204ec05c80d90c3a2c4c12b819101ad03662ee80151c722c4c2bd81591546383454a40b981c6014c2ee8b5d01b22a7471c8baf0c1202e20c8c4e5027a398c1c18695092e32c4205833b067a157428d865718961b820c7cee50dd21dd2071c0690276063c02985dd01c636ac58583a516b62e7c1f381da81c7038c1d280ed95360fac11d820d162600545d240e3953a2e6c1e58b5c81b32a740fc8baa81af04ec2ee829b208e022424980d708d23bc424b8cb1085e15742af852105ba329c5fe82ff0596195c42340d78de62ffc37d87790f220fac06a87b51ff613fc41384a1038503562638bbc81732c4c0528e24802f038c00b4069817203540208b0b00d200541f08db10482051206ac0b900d200541f0904d083a09e447588db161a105455b408f8cf611fc6914069817224340208053050a2c2c29a890d00a618745898b0b017203546a3824b00be01040408569011e0e7c03480791c9e32c433d8187032203b45fe85c90b960ba41b2830b11a9035602980b9121a1874020821881732c2c05c80d514ea0e945ce81e31c66085c5af825f11fa2eca06ac0b91b562c2c02985dd01ae078c71982170f72097c06c80151d3a035429382b911fa156a06cc05901060f8c30e85cb0b8e0e8c2068e7881af02e46d58b0b00a617746b38c91074a2e7c56883e70cf9035602c90511c6633dc7c640b9817229d454f80d5041a2eda06acb0b01722a7c1f58a75002a08ec58940b99616014c05c8a3b01ae03543048b0b0172149a06aca7d04ca0fac1d28a710bba29ec65884cd0a2603541fe40d79616088405ccb0b056e02e406b80530c12150206bcb0b00a6177430e82bd074a0a6c54d40b9856e2c2c02980d70bba083405c8adc81af036415b80530c12041c0218b0b00a6177415f805f01ae1c8422e821b18fe30aa06bc3b101ad0afe1d2820d1749036658583eb056e014c2ee861d057e12e401d80d915b90afe14d8144856f2c2c1d282b70aca2a6a15ec0b9151d0ae605c8ad8856f005458981591615035e06b8b62853f0294044429b8036157c6584241848238ca14ac6cf1d9d0a1602f84411ab90a0e2a28c8f1ac9023e02f804100d20e7c03b807917fa01040408db1011e0f141748ef1191d086602f8598814b1bec05286f283f3159c5ae41d19a3e022a0cdc3a51749064e2898cb0826724c4086d0770b61) (ReplayFast.packedGroup 6 0xa03fc38908e23842033c06700fe0fe4001801501562f045db84cd0aad02ae006806680ff000c2ee83f91cb6014c00a8067001a0e2434884e50dce05ec3718927172e0c2426280c280cf0fe4001801504162d9a02ac00900aa000c1fc8e5b00a6183411588b7204e019c6b6829911d206cc46889130b42407c0608afe80cf000c1fc8e5b00a600ce1d283eb002a2d9c5ad849500663e2202ac3f90006005410d80090a0e00361f581e28013003400183f9002a2d1c004800d1cb6000c52f8e470bd22cb2006c0031cb60fe40298e47149d00261f580091cb6017c00683a10a2601541fc8003002a396c5a38b2b14be391c3338b2c80ab396c02f83a10a42144c00183f900a6391c115860d095a0ddc155825f004b0fe4001801514ca3b2c53e400d801a0fe400180151cb62d1c5958a5f1686391c1428b2c801b396c00183f900a6391c29340099ede0fe472d80530006391c64840039626396c00680090006009427e8055028a38e458a405580aa134c0738e9880ab396c1fc828100a63dbc0828e3901ba2d1a012c3a51cb62a6c01290770a8100961fc8e5b0502014c54983a515362a547eb8066801b396c2d7800300aa00940068a9680ab000c1d28054804b000c72d8393001200941d28e250dea1d8c02a80670152134c74c83b10399019e72d854109a638e474c8aa680ab396c09c8a9a804b000c00d8e5b07f2014c0548a908037396c59680a91525000e00481591cb6000c0a2810d00060514006cd4b1cb5000e1fc8e5b0006014c0a28009165a2d4c01e85b11c7230cc0d54003828a002400184fd001a006c71286f50ec6396c71c84d30049006e1d28b6101de132c2f08128801b003471286f50ec61bec3c88e5b1c720fac04c801b00aa3a640628b4680ab131c02a8b410c2e037a00dce5b1c72006c012ce991629006e72d8e3904560fe425f84c700aa02ac06a8b410bc23fec30b838915ce006c03f8c870175003672d822b074a2d8459580ef00361784822851680070514004800309fa396c02f83a10a36148424b842f08560e94269802500ce022424986fb0bba178437480ef001a06941c08dcd0d0e097c11e84a9106a156418083651a21019e01e8af4804b134c1d28025007a2d54077895f197900962698e5b1c72124c2f08b148007051472d805f0012000c1158e390742144c012801b208a022437d8779074a0fac72d806701de03162bd907908f1019e72d90791f9900963628b46800700242c5800307620a5c3628bc08007396c6a28009010a411404486f70dea1c343b183b116c62e4c56c825b17823a64226845b0005003603380f30de5002672d83f9001213f4527815f00a6009400680c5028a38e40df80d7154215ec5498e9f0f1a1d8c63a827b0c7607ec3b1872b18ea09ec3b2873909120dc47d9846108ce11940d440c581a6003672d84fd07f2057c0298009004a02640c983a5001a066c0da80c5036a396c0718e39039106d672d8f6f1c722d3c4a38b508337066c49d858081c70e945e283d50b0100360c9800d0012057c52781b501c6132c2c040e3836a3b9c07141b587f2396c0298ae881c7038c5c8419b87f2396c0298b4107d607720c9c193074a396c27e800902be00945bc8b7302aa3a7c71c876103d22dfa006c00902be009452784fd001a06dc1fc8e5b00a6071c1d2819b036a3a7c3b1872b039607ec54d87990af635f20e5c3a503363a7c1ae8762838f396c7b781bf152506de00680d382be293c54b80d31cb506d672d8a95037e2d6a0cdce5b154206fc5cf40ef9cb62d6c71c8b66801b03bc04c800902be009427e83a5001a031626581551d3e1d845ff89fd1cb623ac71c820916e5003672d815f07f2014c27e8f6f1c722d1c72d84fd07f2057c0298f6f1c7203bc004802507d60fe472d8053165a2cac10c800d0189064e72d815f07f2014c59640ef8012057c27e83f91cb6014c5bc8b41074a2e7c71c80ef1779057e0af8a4e831b1c740db41059cb60fe4140819a80ab13342638bb080130634082800907f2396c02981b5099a01540c98aed074a17bc72d8a711c7229f477183e91d32144c0e34193836a015472d8a6901a706fc49840559cb6133406985ef00aa064c02f83a10a2616040fd83e91d32071e7ef876480ab396c51d8c9107d638e4729805514f9034e72d84cd074a2dcc02f8e3907422dfc2898e990eca1de406941b587f2396c0298a7516ee32d41d28b9d00be38e40df83a1176e2a7c2898e991ee2072a0c9c3a50411063672d8193008a0fe41d2818d0f5a147a0c6c009020a16c429a84cd0319066e029858a832704140c98526831b0ec40c641939cb601041fc83a50a3e017c03c83a103de304a082c10502bf13f472d8041092a0512082c3a51cb602a40048a75147629c41f584cd0a4e38e453e8cb10af2178474c85130eca1de413385c081c717bc13081928013002472d85430289002607181050012057a0c9cb1b01e61cca004c0091cb62d1c5bf83a9057a2a9a0a1cb9902863eca0bbcb1b0287380c399400980123b9c2f08e5b0752050c0bb8a931532134c82987650e7223ac58d41779cb6066c1d4814302ee396c0cd805f0752050c1ef808108d20bb43128ffb0cee135c70283b1091a05045a182411962146c2c34143965a2a5c2698e990ec223ac079400987be396c0a1800882ef))) (q (ReplayFast.packedGroup 6 0x10bc7788bec822b4004060819514d102de814811480ff139c30d807e801f105407e867b025a12143b4876d0e921c3400780b683270fdc0c941a981ce066c0c88b2a8337297c073c0e7035a06cc0db90710386066c0e181cb039a06a46578e250de62ffc5ef8bb9174209b46a38ad8835307345b18b61035214ca0e6cbb3195e2d7a0e5c16f14ca29e453b8461000e224453d41c3838629a45bd8b5316ee0eac5b98d471d722b1a0dbc1b720e206b20e1c24b143d06de0d680e7038606dc0cdc0c5033609941fb8caf06ea28c20dbc20d036d07261ec8d24836f06dc26e8097083a419c1328a65023229ec73089e51a6634920e1c1b3035a039c0e181c7943e0edc5bd41c389ba29a404b8b5316ee06946a38b1303f22dec7c78ac680230eb456f40078bce08041fb84f720e6001c00841bf8c3234720dec26d177106e61db8bb2836f351c80041b59d2e29e20d9cff1035b0fdc06981e3018106ae1db8a78807315e401c83f709ee177c101859100221d620d4cd47035106960d58b7a828b0f5c79a82951901050e02980d6827b0eb4562413981fa0352094c19101a503d614f8bbe81cf04a45744081801202040b740d5807201440ff8da08103006c070909119f23d7457c817102ce00a458985e30c2a2282019c3f70b66034c61980f30cce074c2898cb101a9006e00d80f5154603d4073813d009202042d9803281eb2c4407a83b7142103d6773804907be02042d9879501ea30fc0a2813916f62efc2f1814301722e4a09cc3ab161103d60748139034a36bc0a0805f009202042d980f4834b0f7c3ca80f31dce000c2f3826502ee037a09cc3ab0a3d006e00d8aa3027a2a8c02080810b66039c019c14507562a6a00dc01b034a00cc5b18b7b02722852019c033050a0edc50f41a5803602042d98041034a05140d68b6316f60d743808bdf163106b60d4828503570eac5b941a987562bda0d2c0e901e60a1406940d182aa085422c401b80363d3472380ac8037006c55180d1027b0edc50540d187be01046d880d1187a0fec08c813d034a0b0c47341a5951e03ec435401b80364244056419b96c600ce1db8a1c8037010461e80d1033600cc00d8b630da22e8200dcb1307562d6c568801b1715066e00180e901c6034c00d80de832b186480b416f82de29d20c9c267183506360aa8a5482f7186469d416f9a5603020afce970189002e10085e700160004181400b840209942f3800a82b341845f04145892e32c475f8cf9065104e60288d3f01fe00e40ff86ee823f047c15881c31ad1002609c8b3f001204e4838801c82770eb45ce4139801204a464280c28267017402d83948253138c070410d941204161d68a708007000c5c640f380062dd2077c003179903a60018baa81cf000c54e40e380062b4a070c0031615037e0018b1e81bb000c59040db80062c7206bc003142503560018b1681a7000c5ae40cb80062aaa004cb0d00122ba2062ca79076e2822004c4e3003a0024061c0031679002600480c080170c0c146800b031a1cd2060c00314e502ee040804100be03d2033c0671765025674780950c2630841248195055a076c1544067876e28b202ac61b1ecd00ce1ed80411d66101414e8d5c803b000c5d3401b89ee0b02004c13b129e0edc001813b1455000e1fc8003002a002458a400d8a060072004c00d0012015406e85af1cb5002602a8009074a396c00680a916e6118c3b1803280130fe472d800d0152014c02a8009003603747b740559cb6003452781bf0289003654880099cb6002427e809907f2015483b8003074a00540b78e5b0012003409940559cb6002427e82250006140c0338171008a01546d7824f03ae02ec004800309fa140c72d8225008a015412781d9035a033c1fc80150a5e18242b740bb84220bc4065811301d2125a02ace5b001213f483b8c908067134c829400d8012019c72d800300aa00cc7b480ab0486140c3068e1f043a033c81f8f8502e2011404c80bb166e0304108800d0aea0ccc0f986cb054a13ec72484d300522512060c0091cb6000c01982430a063c440d680cf0c1a08741fc80151e9102ee0048e5b000600cc10e82430a0603847898d0f0c1a40fc7c2809907f2005462f82a52052408c12940339cb60e941d88ba100be00ca055c1251619019e0338f6f0012396c83b858a80cf0fe40018e5b00a6002400a82b31a96369a02ac0031cb60fe400a8009056630fc29340339cb600246ac80030486087404c83f9002a184415382ad06f20b92012c6111c2100261fc8003002a2c5400485e915f2057c1f581e315e9002600483f90006005458a400980662bd4012800900aa002410383a507d62e741498ed880ab0fac5bb82451db100ce004803303722bd2019c0250012026401983f90006005430480da8067000c72d8033076229e45bd8bb90082417413284591c0e2e4a019c0330a4e000c72d805f07ba11a404082ed04aa01041fc801501e900ce1d280031cb629c45b9804120ba134c1328b8b037a30f45684025800600241fc8015004a2d9c1fc8003002a396c72381b914f900960128af503720022012c0031cb6391c648805f07d60e8428982670049003672d805f008632646dd90028013003400483eb07f2000c00a8b4703c62caa006c00900aa00cc1fc8003002a003458a403387f2396c02980670066) (q (ReplayFast.packedGroup 6 0x5ec057807f16c6014c07a8bbf204a07d45dc40f5815a2d8c073c03d07dd01fe03f8f4d015d02de0c88a1c815f04a4056407f815a2c4c2a98af480a702b404280070352014c02580af00fe02dc5a1821f01ce2d1412183d90a0636140ec857703461bb41338d7e81cf02b40c480ae816f0edc057c053015a021404c81a9000e16cc057807f016e090c30980bb01ce286205bc007142e01fc0578053015a02140d480071a9602141fb80990b662d145a180b7167615e40ca8619167e0e3c1338b4101ea11843cd823f1ae21bcc5268005011903d650b80bb843a0a9c15682cb06a604ac13f80d903e63aaa029c0ad010a06a400380bb0186184c0298b4301cf087c066cf850a7e38aa029c3b700a502ee056800700a600d41f78b4480a702b404281a9000e16cc057807f142e014c5a140b782f62d0a057c0ad010a06a40038a171a9640c2056ca4f2122038204ac41d0b06038a047c081003901fe00380c2806f0d4c814803680a7352c10e804500a5019e1c7839080a7186460a81331eb1002620a88ca800f02ec04c800907ee16cc4758375000d003e10680f2800f001c00480bb00fd001e0b88009010a02ec0a180e7000e02b42d9800f1d2e083405d81a4803308345634009800e00640298067001230fc53486750369019e0038009187e0024504800700a602b42d9800f1d2e4002004c0670b66006404c805302e2066c13c8edb15f209940048475083a2adc260841509ce278a033c5b3003202640b8819b00a602b476d800908ea107413c8ad711d63b0a029c00700ce014c00c80c1000e40ec08a80f280a7050c00cc007003201ac07080531d1e057a029c00701c205c404c85b303363d4c0294069875a2b42033cc3f0181014e72380948033014c00380671d1e00645044067800e05c40cd8e471421014e00380c11c8e035a01cc05d04fd002607080070012139c7154009801200963b98a108013001c0128e970b6602b40b88009010a039c007878e806f0874121804501ea3692012c17100120214073800700a60066121821d0049003e022907700d1001e589809902e2019c042800908ea038476d8019015a0fdc2d9841d000e3d4c007831b04f223ac01b8ec3015d00de23a841d145e287c5068a1d08c210544188fca801f02640b8808500123b6c05683f70b6600e4028808f08c2130400786a3023609e4475817d1aee2dc2007c57907ee00dc057800f02b102be56184af158d023e5c88b7915ae178c69f8415015d00e62bc8a2f1446287c50684610982178c0474007813205c40338085001211d40708edb083a006405685b3017600e418d823304f223ac003813916a63ef45bd8203136d001e5178a31143e28742308006807302640b8808500123b6c05685b3016e033423084c100721a8c08d827911d605f45c9867516e105f62308475083a15e433d84830ee21da43c88d9f20b23ef441840398072056631e8b54819b2ee433a8b78816f15e45178a311446287c50684610982179c047c415011d00e601b857907ee19ec0078ac300722b62033cb1300ce02ec00c80b680cf02ec033857902e2006407080ad07ee002453b8a0914d211842608d3f0bc61c042738615078102ee7f880e080cf006403380c5016f062403fc20d143d019e0b8809901ce006407085b300ce08fc273861b201a01fc7f98135016d019e05d80e100ce02b406684c108c2139c30d890b033205f2066c579177237645c840bb80320312033c01901c2138c03340199626038483881710032021400480e10082210476d80ad0b6602ec2bc8db902362c3c23084c11d8e19ec24187710ed21e4479d858f0bbe2c6200cc0ad02e2039c066801914f62eec1368adb020e351c7ac8eee80330384838817101ce011405685b3003201a602f8497196235740ac8076803303340d6817101ce40040d2801900d106b6070907102e2039c6a5878e819b2c4c070817101ce002406690710f1d033602281b1019a35720c4c03507dd04e67cc88a8822b038c09c80d281eb07c413f40ad831205c408a820d02e203d408a80ad035a13741fb80990b663ccc50f88eb06e906b60b8811501ea035c0d3c0351802022207ac17101ea062679480e0828b178c0d3413780d609ca048ce47012100562fc80148257004c1e640ad815a3fc40e340f5822a06a4095828100a641c409b8045035a0a0402980f5031200662bc86b711ae178c65484f503fa006476340f5831201a62c4806907562b6401d80f4826f01140d6828100a6051409b906c835b0a0402984dd1aba07f420188d707b22c4a0a2c28100a605140c4c1c91ddd051603483ab19f22eca034c06915a104ae095812da0e20382095c1a9022a05140958d471ab60692095c12b09ba01140c481a500be04b20c4c12b035a062458841ad9ebe2c4a0c4cd4b043a0eac568803b0312186c7f98b8a8257014c07481b7043a038c20a81ad025600ec0c485df011a000c6a086f7047e0aba0a2c1b3035104de0838137028906de6ad8052836703840d881a51eca41b20d8c4e31a962dda0d6c0df0486009208ac1a9022a06b40d9810d0182137471583970a6206c41fb8a0914f634fc2f1870104721c1a0d9c0c5035b0a040299071035a400208ac115018a29a40df80c0816f083c05b4115835204540d6c05f008a030426e812d892e32c46ae8fbf1dee) (ReplayFast.packedGroup 6 0x1ce45ff800507e22e72002c6a909b6180c71c840117660f4c1e385ed02a233a466a825f0cee0eec04f4001806e00145da80011775001601b8005022203ec04c841d02ce00a449084151619001601b803d01f6107400385b91b0e0014432841520d9001663e8b0f01f600040028b9c800f026406d801d02aa001a01ec037000600f45d88a77099e019e72b83b9047500f6000803d14e900e61d68b9e806f1bfc070400581320554214889d022e219a001caf90006001484880388007001401b800314f9006e32585be800b03848408005006e006c060405b878e402a002c00501e60014001805b07b62dfc301840480b7001401b8a68800b00dc002801d0006019a002c037000a037c8488a7a800b016c01b800501c1001e27484cf01c6107407d8415125e045c4d74005a122000c53e86071e7a0f240038043000a40046a58cb1092e017c6ae85231a86089c80b810304d6326c194852903cd001e0018a7d099e04c4833800700ea400453b849702aa0fd46c484270ed21d6c1a64007a0ce04c40018a7d1c7229c40298ddf14ed0016003800480eb419c20e813100ea087426d82c7029e262203ac11920de136c4fa4067976e420453a405b81c2424402d405d882a2b5a02dc037000629f40868fef018900e600180dc806f00dc070803315f23d9402d8d4b161202140558039000e1e2202dc6071a762bd47128607161a15ac80b8b0e80732c3455b8147080d00de0198af914220edc1d68b111fde2c22019c0031629006e1eb8f3c8033315c04540078c0e08746018f591832017402d810b078e406a002c607045607046e540038006001c5744003813200140428081000e00e400180e1000a0064019807501f6099401b85b30132019c6c38e97003641b203aca0d1b0e3acc568824f067e2b0a019c019000a02140708003007200dc50f8ac71d6603ec127825116a6021c5b88fbd023d006600280850132020403f8265000a03840018039006e001c2d98099003203ec01980671b0e006c029906c80cf03ec2d9801b145900ce07d8265000a03840018039006e001c2d98099006636e408d801b01a22ec2019ca2d000228ba00cc00501c2000c01c800707ee283456d8ad51b0e15e47fc8ad100ce014c56b400581c2025467c80990b66001c01b800301c20014019816f011e099404a801901f60474068807500760fdc7ae8bb90bce0eac5cf8cb10a2639147464095811e00cc00280e10006001c0988ad501a23a045d8408f8066038401b8b77011e33e45bc408f813200cc0b7803700062b1c08e83f70b660554842871317fe23ac04f4033800600dc00385b301320274132801901f6006a00cc003006e0064521401b88ea105420e88db00362192000c415024203ec6df800101f6171200dd02d04fa0b641688112800702640198003011e006c586408f81c2023c03f8265006e16cc04c84cf04f2136c46e408f80fe00dc00382650b66026413c802902ce225a001c0e11d2e000a007cb91093e2e7a005c12506d2074476086fb0df21ce438b841e80072c4c001800507b601fc01c800f0016023c04a8db8811f1d142f1826502ee288a005c00f000a0214001807f0072021c5af8a2d001636e45d9813f1c462e3c05c8b9c801f000c00283db00fe00e4076800f0e8a2bfa007c0ed001e36e409f8afe801f178c1fb8a1d0da2064c333826f145100160078b13000a05ba019ca4f041a01fa007c07f1626293c0528ec080070264007808501be023c01c80d700fe00dc07680031f4e00ca007c037001e030204ec037015e29a201cc00700722ba204ac141161900e604e8095016e36bc08d8ddd00723a0458740b780fe03fc06a8af4813b025404e80b701763b9c58640bb80fe34fc383873904ca2bfc82b8b12816f027403f8d3f0e0a1c5c38387790e021cac63a80ff01aa00e404a83db076e0eb4028806b000e0fdc23a84cf1a6e02dc088841d01763b5408d8ab71bba10543918b0e817711d420e84cf159a36fc20a8f5b125d02de3a281451729027603f8d3f0e0e1de4380872b18ea03fc06a83b7075a0fdc0a28b64812b0edc1d680ff0072069c035803707ee29a40628d3f01aa3a5c380870714f631d439587790289021e04c808188ea020201cc007018603fc0358037000e069c2d980f30182099469f80d50e0e034c39c8c3f146630cc58d80031dce3e9c01c407f806e2be203ac11104f22172029c615202d00de0298f65006d00f608e808702aa129437c4037807a00dc06b4053806e00f4056805307ee0274516403d807a02b40298051006a03fc37683ef0e021c0c37a86f1076e386403781fd00ea3d9407480df016e3d8203ac01d176a2ecc30c80cc807b00f41e88af4807300740888094806f01ac01e80ad00a6001c04c85b3008a03846a5807f0072049401b8eb7177e065460a8f59009e03dc6e08bba807301fc0708d4b000e02642d980371d6e2efc0bd8bb4806f0874121861301760a9c156803705960dcc01c8074816f090c06f40af87ee0276133857d057d01fe056800587ee099c1f780050002088a01ec0ad00fe03d405780b7015a014c00383f7013216cc0738125099e045430c822b00fa03dc57a803d1c2e1bcc37c8bff0e2e06141b382ab04be40a4165809d0226013c7c04115815a06445b140e796be039c7a68bb481cf039c05640f5815e)))) (q (q (ReplayFast.packedGroup 6 0x1fc0338011211208cc60c8cf68023000420e87b90022002442c808103fe2dda008cadb002204f4430887110be218c42c867903fe1d42040c0010f720eb457b407f81fe0a1a039c01707b6100c0398001003e284407f80fd00ae0eb455f4073803e044420e807310ca007c2558111087a219a03ac86d10c60a2442c407399fe005e00f81470262120400b8067803e2ba200bc01f010a051c00b8125080e2ada00bc085003e2ac40a38ad501f6005c00080a91b6d005e5bb800115aa03ec00f8085028e2ac4033806b0dfa005c0b0885700e62edc802860308f5019e56a80fb003e02140a38ab11b6d00160028b3e80cb020c0004019824a006202fc3ad142101560a88018804304bc260854c803f0004070815d09be39fc0b08f7b003e39241b08cc8803f137c0ae81611ba63a247bd8e130026007c02f80830682334417e802100ce09da010ce130042007c0418013068a05740b08dd3112239fc02a8dab086a18b47fa861502da043c84b405582ba137c041806501c239fc26a8e131ba605847bd801f00263a24653819d198e382477881cf19a201d421280550c363fcc0a640759ef605746e9805f04ed019603380651c25019e26f815d096e0f1415080e080cb137c0ae84bb0d5a017c7698f7a80bf32cc070405b80923a3c04181de80af01943dc8e7720a203c41a8403187b200c2023c3db20b6011c848908680a301ac088403f9bca02842da403b9d2e0382018c60f080900be070860f1a120382016c03f03fe03e46fc8d02805310c421b862705aa197a000c0011521006670c86f90e2e00a200bc01716ee000451680a9153d005e516801700a2016400c80450b6612c403c401980a200645d980590b120a042d9879920a209dc0fb8cb102320a6c28a8623122100662f18589050216cc07084b119e6095c30a88d0802f28b4016801717a600641428b6c8033015c00b803b01dd005e070805700b2006414085b30f3212c48288de504ee07dc6588017005e233c5d98515053500be1ec80190b3a16cc140802f0f320164828827703ee0b4c25883d90c1e245c45b85a7122607b429c908b11d100be3cc805920a209dc0fb84b10b2e165448b88b7122614e45d940178f3207c402c905107b23304041804501b200c402d824d005e0bb42cb8016805f03642088017016200bc6768fe080b7011446881d5019e164c05f848b05d9015e0008019155a0004065860f00ad00b60008a2d003200b40658aad0c16015e14085b3058900b60708a2d1d2e3f9411a8b6d0082063c54340198bba0064016840901dd00b62ee8e2901c1006600085b300322a7c140802d07c236c402c8cc10f32062c6f280910b6900b62ee8d0901dd006625f82810b66014402b8a87005a03bc660907102a225245a68ae308be03ec00c405781c2177474a405180022a7a01ec6150cba15d201dc045046900de35986e08067133c70c80ff02fd00a62678d0480370da433f401591160cd448d400f81562ba2000c0010065002e1368bbc800303843018ff50001001e5dd8213176900060008ae8800b105455e4001800200ca001c64d09da1432000c0150066000467e80e080032c3c000800501fe01ac00380030992055479f8ddd0e0a046c38b83ad03060da41db8b8b00362e4a002c0290016000c0038005172a00dc003800f000b000c140800704ba01440028b911762133c0a5803a800b13240aa8057000a00f45c7405794ea0594536405180060a04003825d01c202640b38b0f0992055427089ac807b048c0458c550301002e00580299a160382005c00b0052001c5ca8003006f00dc5da8127007a2a040028bc6807b015c3398a8a8053001c007cb95000600dc5da84cf0b5a2eea005c0e11a16000c003800b001e0a0404c825902ce281c44a83f102aa28da007c003001600040258007050202641308259117e1f6c1418c6f04ea2254739835310b605d4462400b8002012c003800304c200a426781e5172205ac2f6800b001e29da005c05f1c72002c544403b86d219ec093895912c61b4c4ae4029800600dc53a823b07ea2ec2003c0070002009607083db20b5001e02880e1000e009401d85ff0079001e0148007024a022c2b58b0e800f000c01480e114f6016c26782810132098430186a909b6340446e83c7000e233202dc099099e059c0c6805b113e180c45085ed14f21474202839d195a226c35f8453114501460018051149e2c4c1f88b0880b729dc02b8a7080a300a407080031962125c71c8523149e01442158b13024a022c37d8739162217b43018d010d52136c1e3868719a9014624b84270052293c6f68b0e807b14742028d7b00b6102201dc75d142100a601b8b0c803b228444982891131001e4058c6e8003000400e8d29000d0006003801d0002000c1ed8ad7099205540148a0d00a203fc79f8ddd0e061c1408d86f10e2e060c1b48acd1daa2b0c0ff8b38805316e46c38ff8800f00a400e800100062b6c52186ff083a04c456a84cf0c06136c35483f115a2001c08888691419001e2008e39119a2b640a885ed0032115400340298002000c56d8a4303c22b5a00ec00101c500162b58ec080032c4c07080011a5200dc20e80e1000203ec002811110ca105451683b700a62eca002c03701c200040018005099e019c527400791fe0ffc480400594ea00ec63b86fb0de6) (q (ReplayFast.packedGroup 6 0x188c70c86fb0e720a3412f80a51cd5000e004800b0052022c04d8007002a05c41b380230006007400940038012002c014808b06ce026c01380c51f320c3c00380b300360034171853b1cb222d400181c48037002c00480290116026c00380250042002c04d800900523e64045801506d60c3c00380b30b121a4c04b88bb0d7e18fc15a88bd0dd6198c3df801a805300ac74b8028803b0aec197847b02e605e400e807b00e9004e009809a805714c400a800b00120c3c00380b300be023c32e82bb05f200ac1718f448057002c004805f011e0be420980148053002430a809b000e0094010402391c2026a010c05711c1002e00780068013001c0128009001606ac00380250012002c0548104802722ac14488e8801b026c45c82891231002e00580068013001c004800b80b2020c068804b00d500260408007006200940048023015204ea004c0150eba004c0504007810200a405c80150042026c1b480090016034c003802b171e00341d6804d173a0244056402b810200240108035002a385c37c872f0dee1c343788029001605c405c809b06d2034c0038e2b097e03fc09883ad0056105472b8071005a065c243402b959a2b4400680910199001e04080068017005401080290c2a00240158037014601542898039010200d404486fb0ef205c4008801900a20544053825f0082002c56e40418102107404d85e307e601744994039810200dc01480a301360054010802b02e202e40988615176e178c0288147123d00de01080690102008409d800900420eb4040801104da2e7a015c02101fe0052004c015017200840408a4314ea05c420e8051001100a601083b7017229e40408bb315b200440de40238102026c53a8bb3176a17b41d780c300ee2e72010c01502e20164069802100820012010c0310102107401080590106034400a8171004640b434c80570182231c453860301620a244684023810200a420e802100ae008a014c02100b2020c068801502e200a4040801502e2015c42d817902c500a68168062804300540b880d300f2020402280590106051c09880bf00ca21da00ac0d9010a2ba40708367002a008402d808100b2053420e8083030e01fc06884e7003e01f402f809f05f60c5c015862b066a327c01b402181022ba4070801500b2020c06884e701b202141b381a101961d2c010869910e9008604080e115d2005402c80d9010a139c1b381a101961d2c20e809b003e07f423d8881110a180c30a844f0876223402380291105005657480e101b20d9c00a8021007202ac8388b108073139c0d0810901ee00e4039803520e232ec37b86f100de013c73580c7008d008657480e111222c4c0408b0d15d2007c00a80d9026a2c3c01a846100422bfa01cc01f0142067c0ce80870212040405e8061019202ec24e8038802b2ba4070889116260204586808115d2038404d80d9010a1d2c6ab86fb0e7200548388b110bda0ebc146825f014a2c2200ac08115d2038404d80d909ce02143a5809901560a24588861511a2242c00a841d08ee240204cc08115d2038406c80850e9622440a6809881b32ba40708cd7149d035e37d86e91f35035601880e080833a5c02040d38102004205cc02f000901b6495806d137502de040800714f50276040800f0261024e040845d149d024628d8054810334ac070407b81ca424a019c3b7075a00cc5d0407784be0292020c08300822fdc03280be80b7010c06580768093017c0484047810203040fb8054800b0384000cd090c2a34b466b8001008e0044049809b1f32022c02480ff083a046400289ff1379012602888588003342c0008d1700b639aa000c6a30092335c02c80d1010602bc6858001018202e403d801081270f6c02c8041010602bc049806502d101ee0f8809d00f5019616a80eb01ca02dc03d81bb00c9033602680ac8133026443b4079808a033403c40d180b20202035c0790d3201da026c06b009902460358090811f01ac047408b80d6022a03bc077142101e603c8a1080f701ec508407d80fa2842067c22d142103361128a108197041c508404180822842021c043142101160228a1080b3016450840c5826e026a061cca30135011e02380e08153028c054407780b201da03cc05900f102ae102809a80c3007c030407b80b201ea01fc1510141003e0558a108003003c01f80008183003c225800080b7016c000406180c20002032c065001e0cc205fc5b5000102ee03281ce8173003c67b40b780ca0d0a058c00f1f7902be8288000815b06bc00040ab92920002054c00f1fa60002053cc39000102967198000814724b400040a18f72000204fcc950001027603282ea8137003c57c4099801e096204ac00f046102460078236811f003c117405980b20002045c00f0465021e05380008107028c0004081986a000203fc157000101ce0ad800080c70bf427d405f8002018c0f58c3480af003c12b40338002019473b8ee31c661ee420682b6801f03847f880011eca02a4508800f00e6015c0dc400f95d200040568f65001e02a4508805f00662c22039c0010152026a02bc00100ae3cca033c2d51b9d017e00080a900bd01567718000802f39dc0004013824a0152008c001002e004402086fc8023000400b83db003e284408880730146029c0098e4b17ee05241928335065e0cb484882510636) (ReplayFast.packedGroup 4 0x6c00380cf0cba3fb200dc0d5001229ec04d8a791c7e41bc4fc4019808a01aa00ac1510015004e12f8008800b0014057400b800a020a004c00101a1001602c80018eba026c01285890016002405180050026297c0008b46802704b4004cb110016002401280ab005e00c452f801f000629dc26088b100420bd4024400b804a002c38a86f51976162400980050355004e012800b0e2a1bd465d87190ef2028c0098055014a144c013825f14fa0fcc53b401380460062005c009099e03fc01f8014800300942f180550a42005c0038cbb06961bec27a87390016004c0fe825f0052029c03d8f7706aa0002004c0250b1200140044019800e0062004c3ad0012026c012816f005e32ec00d86fb01461ce4016801c806300942c48004801b30a400640259626009401d803280030004036402f8002054a016c0011f6100ae04090668023020400880e0805300f4070402780a60382012c3d901c1008e1ed80e08043000447c401d81022eda00dc0811765006620280e0802b00040c1401380020a3a006c0010515002e0008290801302045ce40078c2a0382001c4e701c10006070800b01020054001809b06d200045368b8f00320eb40a880a1171500060178000800702040038015004a0024005809b0052022c7cc80030bba183c08c88b30f7a))) (q (ReplayFast.packedGroup 2 0x2c0028001001200440338217201e025403e401180020042004c00b0012000400c40078002001c008c0150086004200ac009000201ac0054007817229dc06a801502de29ec230800714e20e3c1f684991be21dda003c00b0012001400080d5002e01540788e87086601ac007881b0c4e18b4022802b0a1e) (q (ReplayFast.packedGroup 1 0x26c006808c8007000405c80110006002408d8093016a0e0c06581a08013004400480d50172000400f805b016d00260048af50026001c06b82688023) (ReplayFast.packedGroup 0 0x140058001002602e40038003025a009c807807d03fa01e40079045013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21799 : (runProg 6 (evenMask 217) (s21799,get4 s21799 0) p21799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h13 h22 h34 h36 h38 h44 h72 h77 h85 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6253 u13 13) u34 34) u77 77) u98 98)
  have u89 := (R (R (R (R Z6254 u13 13) u34 34) u77 77) u98 98)
  have u59 := (R (R (R (R Z6255 u13 13) u34 34) u77 77) u98 98)
  have u123 := (R (R (R (R Z6256 u13 13) u34 34) u77 77) u98 98)
  have u21 := (R (R (R (R (R Z7322 u13 13) u34 34) u77 77) u85 85) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4036 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,Z5854,Z1002,Z1002⟩,(R (R Z2058 u100 100) u103 103),Z2892⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4759 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1201,Z7006,Z1201,Z1201⟩,(R Z2351 u38 38),(R Z3181 u64 64)⟩,⟨⟨Z592,(R (R Z4872 u8 8) u72 72),Z592,Z592⟩,⟨Z1447,(R (R Z7347 u13 13) u77 77),Z1447,Z1447⟩,Z2578,Z3384⟩,⟨⟨(R Z801 u8 8),Z5131,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u128 Z1647 128),Z7665,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u101 Z2732 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z6825,Z1029,Z1029⟩,(R (R Z2167 u98 98) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z343,(R (R Z4780 u8 8) u72 72),Z343,Z343⟩,⟨Z1245,(R (R Z7132 u34 34) u98 98),Z1245,Z1245⟩,Z2398,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z684,Z4928,Z684,Z684⟩,⟨Z1516,(R (R Z7375 u13 13) u77 77),Z1516,Z1516⟩,Z2630,Z3495⟩,⟨⟨(R Z829 u72 72),Z5180,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7737 u34 34) u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2797,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4612,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z6906,Z1133,Z1133⟩,(R u44 Z2227 44),(R u57 Z2954 57)⟩,⟨⟨Z489,(R (R (R Z4800 u8 8) u22 22) u72 72),Z489,Z489⟩,⟨Z1353,Z7196,Z1353,Z1353⟩,(R u44 Z2436 44),(R u128 Z3297 128)⟩,⟨⟨Z715,Z5064,Z715,Z715⟩,⟨(R u27 Z1554 27),(R (R Z7448 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u36 Z2655 36),Z3568⟩,⟨⟨Z914,Z5404,Z914,Z914⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7764 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2829,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4739 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1151 21),Z6940,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u37 Z2278 37),Z3105⟩,⟨⟨Z511,(R (R Z4824 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1396 27),Z7266,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u128 Z2475 128),(R u128 Z3313 128)⟩,⟨⟨Z768,(R Z5099 u22 22),Z768,Z768⟩,⟨(R u91 Z1597 91),(R (R Z7526 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2682,Z3689⟩,⟨⟨Z936,(R Z5506 u22 22),Z936,Z936⟩,(R u101 Z1941 101),Z2862,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4044 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1012,(R (R Z6721 u34 34) u98 98),Z1012,Z1012⟩,(R (R (R Z2062 u72 72) u100 100) u103 103),(R u128 Z2896 128)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4763 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1219,Z7027,Z1219,Z1219⟩,Z2367,Z3192⟩,⟨⟨Z603,(R (R Z4882 u8 8) u72 72),Z603,Z603⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R (R (R Z7353 u13 13) u34 34) u77 77) u98 98),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,Z2589,Z3390⟩,⟨⟨Z806,Z5158,Z806,Z806⟩,⟨(R u128 Z1652 128),Z7680,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2753,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,(R (R Z6839 u34 34) u98 98),Z1033,Z1033⟩,(R u44 Z2175 44),(R u121 Z2939 121)⟩,⟨⟨(R Z352 u103 103),(R (R Z4785 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1251 u72 72),Z7140,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2414,(R u128 Z3245 128)⟩,⟨⟨Z688,Z4975,Z688,Z688⟩,⟨Z1537,Z7400,Z1537,Z1537⟩,(R Z2642 u123 123),Z3517⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5199,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u36 Z1825 36),(R (R Z7743 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2801,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4664,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1137,(R (R Z6917 u13 13) u77 77),Z1137,Z1137⟩,(R u44 (R u36 Z2232 36) 44),(R u121 Z2975 121)⟩,⟨⟨Z496,(R (R (R Z4805 u8 8) u22 22) u72 72),Z496,Z496⟩,⟨(R Z1357 u89 89),Z7234,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u44 Z2442 44),(R u128 Z3301 128)⟩,⟨⟨(R Z720 u77 77),Z5079,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u27 Z1565 27),Z7474,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u36 Z2659 36),Z3577⟩,⟨⟨Z922,Z5412,Z922,Z922⟩,⟨(R u101 Z1893 101),Z7803,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2837,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4744 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R (R Z6972 u34 34) u98 98),Z1180,Z1180⟩,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4834 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),(R (R (R (R Z7297 u13 13) u34 34) u77 77) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2483 u108 108),Z3326⟩,⟨⟨(R Z773 u77 77),Z5108,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1620,Z7533,Z1620,Z1620⟩,Z2691,Z3742⟩,⟨⟨(R u91 Z964 91),Z5674,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1961 37),Z2869,(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1018,(R (R (R (R Z6769 u13 13) u34 34) u77 77) u98 98),Z1018,Z1018⟩,(R u121 Z2109 121),(R u128 Z2900 128)⟩,⟨⟨(R Z295 u72 72),(R (R Z4767 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R (R Z7058 u13 13) u34 34) u77 77) u98 98),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,Z2378,(R u128 Z3198 128)⟩,⟨⟨(R Z613 u108 108),(R (R Z4889 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1501,(R (R (R (R Z7358 u13 13) u34 34) u77 77) u98 98),Z1501,Z1501⟩,(R Z2593 u98 98),Z3458⟩,⟨⟨Z815,Z5164,Z815,Z815⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7692 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2778 u22 22) u38 38),Z3816⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4387,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R Z6844 u34 34) u98 98),Z1037,Z1037⟩,(R (R Z2217 u108 108) u123 123),Z2946⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4792 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1324,(R (R Z7173 u13 13) u77 77),Z1324,Z1324⟩,Z2421,Z3257⟩,⟨⟨(R Z694 u13 13),Z5023,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1544,Z7426,Z1544,Z1544⟩,Z2647,Z3525⟩,⟨⟨Z883,Z5292,Z883,Z883⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z7754 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2805,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z6924 u13 13) u77 77),Z1141,Z1141⟩,(R u44 Z2236 44),(R u121 Z2979 121)⟩,⟨⟨Z500,(R (R (R Z4809 u8 8) u22 22) u72 72),Z500,Z500⟩,⟨(R u91 Z1379 91),(R (R Z7248 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2450,(R u128 Z3305 128)⟩,⟨⟨Z724,Z5084,Z724,Z724⟩,⟨(R u91 Z1580 91),Z7481,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u36 Z2663 36),Z3615⟩,⟨⟨Z927,(R Z5443 u22 22),Z927,Z927⟩,⟨(R u101 Z1902 101),Z7835,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2850,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4749 u8 8) u72 72),Z175,Z175⟩,⟨Z1184,(R (R Z6992 u34 34) u98 98),Z1184,Z1184⟩,(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4842 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z7304 u13 13) u77 77),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3353⟩,⟨⟨Z777,Z5113,Z777,Z777⟩,⟨(R Z1631 u64 64),(R (R Z7633 u34 34) u98 98),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R Z2697 u100 100),Z3747⟩,⟨⟨(R u91 Z973 91),Z5790,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1971 37),Z2878,(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z6789,Z1025,Z1025⟩,Z2162,Z2904⟩,⟨⟨Z300,(R (R Z4773 u8 8) u72 72),Z300,Z300⟩,⟨Z1236,(R (R Z7118 u34 34) u98 98),Z1236,Z1236⟩,Z2382,Z3204⟩,⟨⟨(R Z617 u108 108),(R (R Z4898 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1507,(R (R Z7366 u13 13) u77 77),Z1507,Z1507⟩,(R Z2618 u59 59),Z3473⟩,⟨⟨(R Z824 u72 72),Z5175,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u36 Z1773 36),Z7701,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2788,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,Z6859,Z1041,Z1041⟩,(R Z2222 u123 123),(R u57 Z2950 57)⟩,⟨⟨Z482,(R (R Z4796 u8 8) u72 72),Z482,Z482⟩,⟨Z1344,(R (R Z7182 u13 13) u77 77),Z1344,Z1344⟩,(R Z2432 u103 103),(R u128 Z3293 128)⟩,⟨⟨Z711,Z5033,Z711,Z711⟩,⟨Z1549,Z7440,Z1549,Z1549⟩,Z2651,Z3550⟩,⟨⟨(R Z908 u22 22),Z5354,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1879 37),(R (R Z7759 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2815,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4735 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u85 85),(R (R Z6929 u13 13) u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u44 (R u36 Z2240 36) 44),(R (R Z3074 u59 59) u64 64)⟩,⟨⟨Z507,(R (R Z4815 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1388 91),(R (R Z7253 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2465,(R u128 Z3309 128)⟩,⟨⟨Z757,(R Z5091 u22 22),Z757,Z757⟩,⟨(R u91 Z1590 91),Z7516,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u36 Z2667 36),Z3661⟩,⟨⟨Z932,(R Z5491 u22 22),Z932,Z932⟩,⟨(R u101 Z1934 101),Z7849,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R Z2857 u103 103),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4754 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1197 u85 85),(R (R Z6997 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2342,Z3175⟩,⟨⟨Z576,(R (R Z4852 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7333 u13 13) u34 34) u77 77) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2563,Z3376⟩,⟨⟨Z789,Z5124,Z789,Z789⟩,⟨(R u128 Z1641 128),(R (R Z7647 u34 34) u98 98),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨(R u91 Z982 91),Z5802,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2011,Z2888,(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,Z5857,Z1005,Z1005⟩,(R (R (R Z2059 u72 72) u100 100) u103 103),(R u128 Z2893 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4760 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1206,Z7010,Z1206,Z1206⟩,(R Z2353 u38 38),(R u128 Z3186 128)⟩,⟨⟨Z593,(R (R Z4874 u8 8) u72 72),Z593,Z593⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z7349 u13 13) u77 77),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,Z2580,Z3385⟩,⟨⟨(R Z802 u8 8),Z5135,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u128 Z1648 128),Z7674,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u101 Z2734 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4180,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R (R Z6829 u34 34) u98 98),Z1030,Z1030⟩,(R Z2168 u98 98),(R u121 Z2931 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4781 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z7133 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2401,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z685,(R Z4957 u22 22),Z685,Z685⟩,⟨Z1528,(R (R Z7383 u13 13) u77 77),Z1528,Z1528⟩,Z2632,Z3496⟩,⟨⟨Z830,Z5184,Z830,Z830⟩,⟨(R Z1815 u100 100),(R (R Z7738 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2798,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z6907 u34 34) u98 98),Z1134,Z1134⟩,(R u44 Z2229 44),(R u57 Z2955 57)⟩,⟨⟨Z491,(R (R (R Z4801 u8 8) u22 22) u72 72),Z491,Z491⟩,⟨(R Z1354 u89 89),(R (R Z7205 u34 34) u98 98),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2437,(R u128 Z3298 128)⟩,⟨⟨Z717,Z5065,Z717,Z717⟩,⟨(R u27 Z1558 27),(R (R Z7449 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2656,Z3570⟩,⟨⟨Z918,Z5405,Z918,Z918⟩,⟨(R u101 Z1890 101),(R (R Z7766 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2830,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4740 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1152 21),Z6948,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4826 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z7280,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2476,(R u128 Z3314 128)⟩,⟨⟨Z770,(R Z5100 u22 22),Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z7527 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2684,Z3690⟩,⟨⟨(R u27 Z941 27),Z5552,(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1957 u98 98),Z2863,(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4046 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1013,(R (R Z6738 u34 34) u98 98),Z1013,Z1013⟩,(R u121 Z2093 121),Z2897⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4764 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1222 u8 8) u22 22),Z7028,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2368,(R u128 Z3195 128)⟩,⟨⟨Z605,(R (R Z4885 u8 8) u72 72),Z605,Z605⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R (R Z7354 u13 13) u34 34) u77 77) u98 98),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,(R Z2590 u98 98),Z3413⟩,⟨⟨Z807,Z5161,Z807,Z807⟩,⟨Z1653,(R (R Z7688 u34 34) u98 98),Z1653,Z1653⟩,Z2764,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4348 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,(R (R Z6840 u34 34) u98 98),Z1034,Z1034⟩,Z2207,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4786 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u72 72),Z7146,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2415,(R u128 Z3246 128)⟩,⟨⟨Z689,Z5008,Z689,Z689⟩,⟨Z1539,(R (R Z7401 u34 34) u98 98),Z1539,Z1539⟩,(R Z2644 u123 123),Z3519⟩,⟨⟨(R u65 Z859 65),Z5201,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z7744 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2802,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4676,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R (R Z6920 u13 13) u77 77),Z1138,Z1138⟩,(R u44 Z2233 44),(R u121 Z2976 121)⟩,⟨⟨Z497,(R (R (R Z4806 u8 8) u22 22) u72 72),Z497,Z497⟩,⟨(R Z1358 u89 89),Z7236,(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2444,(R u128 Z3302 128)⟩,⟨⟨(R Z721 u77 77),Z5081,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u27 Z1566 27),Z7475,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2660,Z3589⟩,⟨⟨Z924,(R Z5427 u22 22),Z924,Z924⟩,⟨(R u101 Z1898 101),Z7804,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2839,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u8 8) u72 72),Z141,Z141⟩,⟨Z1181,Z6980,Z1181,Z1181⟩,(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4836 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R (R Z7299 u13 13) u77 77),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2490 57),Z3339⟩,⟨⟨(R Z774 u77 77),Z5109,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1623,Z7552,Z1623,Z1623⟩,(R Z2694 u100 100),Z3743⟩,⟨⟨(R u91 Z967 91),Z5675,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1962 37),Z2871,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z6771 u13 13) u77 77),Z1019,Z1019⟩,Z2112,Z2901⟩,⟨⟨(R Z296 u72 72),(R (R Z4768 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1228,(R (R Z7072 u34 34) u98 98),Z1228,Z1228⟩,Z2379,(R u128 Z3199 128)⟩,⟨⟨(R Z614 u108 108),(R (R Z4890 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1503,(R (R (R (R Z7359 u13 13) u34 34) u77 77) u98 98),Z1503,Z1503⟩,Z2594,Z3469⟩,⟨⟨Z816,Z5165,Z816,Z816⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7693 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2780,Z3817⟩⟩,⟨⟨⟨Z35,Z4440,Z35,Z35⟩,⟨Z1038,(R (R Z6845 u34 34) u98 98),Z1038,Z1038⟩,(R (R Z2219 u108 108) u123 123),(R u57 Z2947 57)⟩,⟨⟨Z459,(R (R Z4793 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1329 u25 25),(R (R Z7176 u13 13) u77 77),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2427,(R Z3263 u123 123)⟩,⟨⟨Z708,Z5025,Z708,Z708⟩,⟨Z1545,Z7429,Z1545,Z1545⟩,Z2648,Z3545⟩,⟨⟨Z898,(R Z5321 u22 22),Z898,Z898⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7755 u34 34) u98 98),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2806,Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4700,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u85 85),(R (R Z6926 u13 13) u77 77),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u44 (R u36 Z2237 36) 44),(R u121 Z2980 121)⟩,⟨⟨Z501,(R (R (R Z4810 u8 8) u22 22) u72 72),Z501,Z501⟩,⟨(R u91 Z1380 91),(R (R Z7249 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2453 44),(R u128 Z3306 128)⟩,⟨⟨Z731,Z5085,Z731,Z731⟩,⟨(R u91 Z1584 91),(R (R Z7502 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u36 Z2664 36),Z3616⟩,⟨⟨Z929,(R Z5451 u22 22),Z929,Z929⟩,⟨(R u101 Z1903 101),Z7837,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2853 u103 103),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4751 u8 8) u72 72),Z181,Z181⟩,⟨Z1193,(R (R Z6993 u34 34) u98 98),Z1193,Z1193⟩,(R Z2325 u77 77),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4845 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R (R Z7305 u13 13) u77 77),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2537,Z3372⟩,⟨⟨Z780,Z5114,Z780,Z780⟩,⟨Z1634,(R (R Z7643 u34 34) u98 98),Z1634,Z1634⟩,(R Z2698 u100 100),Z3749⟩,⟨⟨(R u91 Z977 91),Z5793,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1972 37),(R Z2881 u64 64),(R (R Z4022 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4154,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z6795,Z1026,Z1026⟩,(R (R Z2164 u98 98) u108 108),(R u128 Z2905 128)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4775 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1238,(R (R Z7128 u34 34) u98 98),Z1238,Z1238⟩,Z2388,Z3209⟩,⟨⟨Z671,(R (R Z4899 u8 8) u72 72),Z671,Z671⟩,⟨Z1510,(R (R Z7371 u13 13) u77 77),Z1510,Z1510⟩,Z2623,Z3475⟩,⟨⟨(R Z825 u72 72),Z5176,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1811,(R (R Z7733 u34 34) u98 98),Z1811,Z1811⟩,Z2791,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z6891 u34 34) u98 98),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u44 Z2224 44),(R u57 Z2951 57)⟩,⟨⟨Z485,(R (R Z4797 u8 8) u72 72),Z485,Z485⟩,⟨Z1345,Z7191,Z1345,Z1345⟩,(R Z2433 u103 103),(R u128 Z3294 128)⟩,⟨⟨Z712,Z5039,Z712,Z712⟩,⟨Z1550,(R (R Z7444 u34 34) u98 98),Z1550,Z1550⟩,Z2652,Z3551⟩,⟨⟨Z910,Z5369,Z910,Z910⟩,⟨(R u37 Z1880 37),(R (R Z7760 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2817,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1146 u85 85),(R (R Z6930 u13 13) u77 77),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u44 (R u36 Z2241 36) 44),(R u128 Z3089 128)⟩,⟨⟨Z508,(R (R Z4817 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1390 91),(R (R Z7254 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u128 Z2469 128),(R u128 Z3310 128)⟩,⟨⟨Z758,(R Z5093 u22 22),Z758,Z758⟩,⟨(R u91 Z1591 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2677,Z3663⟩,⟨⟨Z933,(R Z5494 u22 22),Z933,Z933⟩,(R u101 Z1935 101),(R Z2858 u103 103),(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4755 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1198 u85 85),(R (R Z6998 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2345,Z3178⟩,⟨⟨(R u44 Z578 44),(R (R Z4855 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1429 91),(R (R Z7337 u13 13) u77 77),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2565 u34 34),Z3378⟩,⟨⟨Z793,Z5125,Z793,Z793⟩,⟨(R u128 Z1642 128),(R (R Z7648 u34 34) u98 98),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u37 (R u21 Z2710 21) 37),Z3757⟩,⟨⟨Z985,Z5803,Z985,Z985⟩,(R u36 Z2028 36),Z2889,(R (R Z4032 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4040 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,Z5863,Z1008,Z1008⟩,(R (R (R Z2060 u72 72) u100 100) u103 103),(R u128 Z2894 128)⟩,⟨⟨Z247,(R (R Z4761 u8 8) u72 72),Z247,Z247⟩,⟨Z1208,Z7022,Z1208,Z1208⟩,(R Z2354 u38 38),(R u128 Z3187 128)⟩,⟨⟨Z596,(R (R Z4876 u8 8) u72 72),Z596,Z596⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z7350 u13 13) u77 77),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,Z2585,Z3386⟩,⟨⟨(R Z803 u8 8),Z5136,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1649,Z7675,Z1649,Z1649⟩,(R u101 Z2740 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4278,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z6830,Z1031,Z1031⟩,(R (R Z2169 u98 98) u108 108),(R u121 Z2932 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4783 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1249,(R (R Z7134 u34 34) u98 98),Z1249,Z1249⟩,Z2404,(R u128 Z3239 128)⟩,⟨⟨Z686,(R Z4959 u22 22),Z686,Z686⟩,⟨Z1534,(R (R Z7384 u13 13) u77 77),Z1534,Z1534⟩,Z2639,Z3510⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5187,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z7739 u34 34) u98 98),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4640,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,Z6909,Z1135,Z1135⟩,(R u44 Z2230 44),(R u121 Z2973 121)⟩,⟨⟨Z492,(R (R (R Z4802 u8 8) u22 22) u72 72),Z492,Z492⟩,⟨(R Z1355 u89 89),Z7206,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2439,(R u128 Z3299 128)⟩,⟨⟨(R Z718 u77 77),Z5066,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u27 Z1559 27),(R (R Z7450 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u36 Z2657 36),Z3572⟩,⟨⟨Z920,Z5408,Z920,Z920⟩,⟨(R u101 Z1891 101),Z7782,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2833,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4742 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R (R Z6949 u34 34) u98 98),Z1158,Z1158⟩,(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4827 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R (R Z7295 u13 13) u77 77),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u128 Z2477 128),(R u128 Z3315 128)⟩,⟨⟨(R Z771 u77 77),Z5103,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1603,(R (R Z7528 u34 34) u98 98),Z1603,Z1603⟩,Z2686,Z3694⟩,⟨⟨(R u27 Z945 27),Z5553,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1959 37),Z2865,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4048 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1015,(R (R Z6754 u34 34) u98 98),Z1015,Z1015⟩,(R u121 Z2102 121),Z2898⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4765 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1224 u8 8) u22 22),Z7029,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,Z2376,(R u128 Z3196 128)⟩,⟨⟨Z608,(R (R Z4887 u8 8) u72 72),Z608,Z608⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R (R Z7356 u13 13) u34 34) u77 77) u98 98),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,(R Z2591 u98 98),Z3415⟩,⟨⟨Z809,Z5162,Z809,Z809⟩,⟨Z1659,(R (R Z7689 u34 34) u98 98),Z1659,Z1659⟩,(R (R Z2776 u22 22) u38 38),Z3811⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,(R (R Z6842 u34 34) u98 98),Z1035,Z1035⟩,Z2211,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4787 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1253 u72 72),Z7160,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2418,(R u128 Z3247 128)⟩,⟨⟨Z690,Z5021,Z690,Z690⟩,⟨Z1540,(R (R Z7424 u34 34) u98 98),Z1540,Z1540⟩,(R Z2645 u123 123),Z3521⟩,⟨⟨(R u65 Z866 65),(R Z5215 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z7745 u34 34) u98 98),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2803,Z3861⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4680,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1139,(R (R Z6921 u13 13) u77 77),Z1139,Z1139⟩,(R u44 (R u36 Z2234 36) 44),(R u121 Z2977 121)⟩,⟨⟨Z498,(R (R (R Z4807 u8 8) u22 22) u72 72),Z498,Z498⟩,⟨(R u27 Z1364 27),(R (R Z7238 u34 34) u98 98),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u44 Z2446 44),(R u128 Z3303 128)⟩,⟨⟨(R Z722 u77 77),Z5082,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u27 Z1571 27),Z7476,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u36 Z2661 36),Z3613⟩,⟨⟨Z925,(R Z5431 u22 22),Z925,Z925⟩,⟨(R u101 Z1899 101),Z7805,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2841,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4747 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1182,(R (R Z6982 u34 34) u98 98),Z1182,Z1182⟩,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4838 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R (R Z7301 u13 13) u77 77),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2516 121),Z3341⟩,⟨⟨Z775,Z5111,Z775,Z775⟩,⟨(R Z1628 u64 64),Z7554,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2695,Z3745⟩,⟨⟨(R u91 Z970 91),Z5677,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1969 37),Z2872,(R (R Z4014 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4112,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R (R Z6775 u13 13) u77 77),Z1021,Z1021⟩,(R u44 Z2130 44),(R u128 Z2902 128)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1232,(R (R Z7085 u34 34) u98 98),Z1232,Z1232⟩,Z2380,(R u128 Z3200 128)⟩,⟨⟨(R Z615 u108 108),(R (R Z4891 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1504,(R (R (R (R Z7360 u13 13) u34 34) u77 77) u98 98),Z1504,Z1504⟩,Z2600,Z3470⟩,⟨⟨Z819,Z5171,Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7694 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2783,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4478,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,Z6848,Z1039,Z1039⟩,(R (R Z2220 u108 108) u123 123),(R u57 Z2948 57)⟩,⟨⟨Z471,(R (R Z4794 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1330 u25 25),(R (R Z7177 u13 13) u77 77),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2429 u103 103),(R u128 Z3291 128)⟩,⟨⟨Z709,Z5026,Z709,Z709⟩,⟨Z1546,Z7430,Z1546,Z1546⟩,Z2649,Z3546⟩,⟨⟨Z899,(R Z5322 u22 22),Z899,Z899⟩,⟨(R u36 Z1837 36),(R (R Z7756 u34 34) u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2811,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u85 85),(R (R Z6927 u13 13) u77 77),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u44 (R u36 Z2238 36) 44),(R u121 Z2981 121)⟩,⟨⟨Z504,(R (R (R Z4811 u8 8) u22 22) u72 72),Z504,Z504⟩,⟨(R u91 Z1381 91),(R (R Z7251 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2463,(R u128 Z3307 128)⟩,⟨⟨Z733,(R Z5089 u22 22),Z733,Z733⟩,⟨(R u91 Z1585 91),(R (R Z7512 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2665,Z3619⟩,⟨⟨Z930,(R Z5474 u22 22),Z930,Z930⟩,⟨(R (R u101 Z1904 101) u103 103),Z7838,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R Z2855 u103 103),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4752 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z6995 u34 34) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2329,Z3155⟩,⟨⟨Z560,(R (R Z4846 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7310 u13 13) u34 34) u77 77) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3373⟩,⟨⟨Z783,Z5115,Z783,Z783⟩,⟨(R u128 Z1636 128),(R (R Z7644 u34 34) u98 98),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R Z2699 u100 100),Z3750⟩,⟨⟨(R u91 Z979 91),Z5796,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1973 37),Z2886,(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z6796 u34 34) u98 98),Z1027,Z1027⟩,(R (R Z2165 u98 98) u108 108),Z2908⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4776 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1240,(R (R Z7129 u34 34) u98 98),Z1240,Z1240⟩,Z2389,Z3211⟩,⟨⟨Z682,(R (R Z4901 u8 8) u72 72),Z682,Z682⟩,⟨Z1512,(R (R Z7372 u13 13) u77 77),Z1512,Z1512⟩,Z2626,Z3489⟩,⟨⟨(R Z827 u72 72),Z5177,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7735 u34 34) u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2792,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4592,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z6901 u13 13) u77 77),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u44 (R u36 Z2225 36) 44),(R u57 Z2952 57)⟩,⟨⟨Z486,(R (R Z4798 u8 8) u72 72),Z486,Z486⟩,⟨Z1347,(R (R Z7192 u34 34) u98 98),Z1347,Z1347⟩,(R Z2434 u103 103),(R u128 Z3295 128)⟩,⟨⟨Z713,Z5043,Z713,Z713⟩,⟨Z1552,(R (R Z7445 u34 34) u98 98),Z1552,Z1552⟩,(R u36 Z2653 36),Z3564⟩,⟨⟨Z911,Z5384,Z911,Z911⟩,⟨(R u37 Z1883 37),(R (R Z7761 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2824,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4737 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,Z6935,Z1147,Z1147⟩,(R u44 Z2242 44),(R u128 Z3096 128)⟩,⟨⟨Z509,(R (R Z4819 u8 8) u72 72),Z509,Z509⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7255 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2470,(R u128 Z3311 128)⟩,⟨⟨Z759,(R Z5095 u22 22),Z759,Z759⟩,⟨(R u91 Z1592 91),(R (R Z7523 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2678,Z3668⟩,⟨⟨Z934,(R Z5496 u22 22),Z934,Z934⟩,(R u101 Z1939 101),Z2859,(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4756 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1199,(R (R Z6999 u34 34) u98 98),Z1199,Z1199⟩,Z2348,(R Z3179 u64 64)⟩,⟨⟨(R u44 Z580 44),(R (R Z4857 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1430 91),(R (R Z7338 u13 13) u77 77),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2568,Z3380⟩,⟨⟨Z796,Z5127,Z796,Z796⟩,⟨Z1643,(R (R Z7649 u34 34) u98 98),Z1643,Z1643⟩,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨⟨Z989,Z5820,Z989,Z989⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z2890 128),(R (R Z4034 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4042 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1011,(R (R Z6715 u13 13) u77 77),Z1011,Z1011⟩,(R (R Z2061 u72 72) u103 103),Z2895⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4762 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1210,Z7024,Z1210,Z1210⟩,(R Z2355 u38 38),(R u128 Z3188 128)⟩,⟨⟨Z602,(R (R Z4879 u8 8) u72 72),Z602,Z602⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7351 u13 13) u77 77),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2588 u98 98),Z3388⟩,⟨⟨Z804,Z5146,Z804,Z804⟩,⟨(R u128 Z1651 128),Z7676,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R Z2748 u85 85),Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4286,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z6833,Z1032,Z1032⟩,Z2170,(R u121 Z2933 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1250 u72 72),(R (R Z7135 u34 34) u98 98),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2409,(R u128 Z3240 128)⟩,⟨⟨Z687,(R Z4963 u22 22),Z687,Z687⟩,⟨Z1535,(R (R Z7385 u13 13) u77 77),Z1535,Z1535⟩,(R Z2641 u123 123),Z3512⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5190,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u36 Z1824 36),(R (R Z7742 u34 34) u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2800,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4659,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,Z6911,Z1136,Z1136⟩,(R u44 (R u36 Z2231 36) 44),(R u121 Z2974 121)⟩,⟨⟨Z495,(R (R (R Z4804 u8 8) u22 22) u72 72),Z495,Z495⟩,⟨(R Z1356 u89 89),(R (R Z7228 u34 34) u98 98),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u44 Z2440 44),(R u128 Z3300 128)⟩,⟨⟨(R Z719 u77 77),Z5072,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u27 Z1560 27),(R (R Z7451 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2658,Z3575⟩,⟨⟨Z921,Z5409,Z921,Z921⟩,⟨(R u101 Z1892 101),Z7788,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2836,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4743 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z6954,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4832 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R (R Z7296 u13 13) u77 77),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 Z2481 128),(R u128 Z3316 128)⟩,⟨⟨(R Z772 u77 77),Z5106,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1606,(R (R Z7529 u34 34) u98 98),Z1606,Z1606⟩,Z2688,Z3696⟩,⟨⟨(R u27 Z954 27),Z5568,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1960 37),Z2866,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1016,Z6759,Z1016,Z1016⟩,(R u121 Z2106 121),(R u128 Z2899 128)⟩,⟨⟨(R Z294 u72 72),(R (R Z4766 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z7043 u34 34) u98 98),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,Z2377,(R u128 Z3197 128)⟩,⟨⟨Z612,(R (R Z4888 u8 8) u72 72),Z612,Z612⟩,⟨Z1500,(R (R (R (R Z7357 u13 13) u34 34) u77 77) u98 98),Z1500,Z1500⟩,(R Z2592 u98 98),Z3417⟩,⟨⟨Z810,Z5163,Z810,Z810⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7691 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2777 u22 22) u38 38),Z3814⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4364 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1036,(R (R Z6843 u34 34) u98 98),Z1036,Z1036⟩,Z2214,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u65 Z447 65),(R (R Z4788 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z7165,Z1307,Z1307⟩,Z2420,Z3252⟩,⟨⟨Z691,Z5022,Z691,Z691⟩,⟨Z1543,Z7425,Z1543,Z1543⟩,(R Z2646 u123 123),Z3524⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5278,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u36 Z1828 36),(R (R Z7746 u34 34) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2804,Z3862⟩⟩,⟨⟨⟨Z88,Z4684,Z88,Z88⟩,⟨Z1140,(R (R (R (R Z6922 u13 13) u34 34) u77 77) u98 98),Z1140,Z1140⟩,(R u44 Z2235 44),(R u121 Z2978 121)⟩,⟨⟨Z499,(R (R (R Z4808 u8 8) u22 22) u72 72),Z499,Z499⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7242,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u44 Z2448 44),(R u128 Z3304 128)⟩,⟨⟨Z723,Z5083,Z723,Z723⟩,⟨(R u27 Z1572 27),Z7477,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2662,Z3614⟩,⟨⟨Z926,(R Z5432 u22 22),Z926,Z926⟩,⟨(R u101 Z1901 101),Z7808,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2845,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4748 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,Z6986,Z1183,Z1183⟩,(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4840 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R (R Z7303 u13 13) u77 77),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2525 121),Z3351⟩,⟨⟨(R Z776 u77 77),Z5112,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1629 u64 64),Z7559,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2696 u100 100),Z3746⟩,⟨⟨(R u91 Z971 91),Z5789,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1970 37),Z2875,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R (R Z6783 u34 34) u98 98),Z1022,Z1022⟩,Z2150,(R u128 Z2903 128)⟩,⟨⟨Z298,(R (R Z4770 u8 8) u72 72),Z298,Z298⟩,⟨Z1234,(R (R Z7108 u34 34) u98 98),Z1234,Z1234⟩,Z2381,Z3201⟩,⟨⟨(R Z616 u108 108),(R (R Z4894 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1506,(R (R Z7362 u13 13) u77 77),Z1506,Z1506⟩,(R Z2616 u59 59),Z3472⟩,⟨⟨Z822,Z5174,Z822,Z822⟩,⟨Z1765,(R (R Z7695 u34 34) u98 98),Z1765,Z1765⟩,Z2786,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1040,Z6851,Z1040,Z1040⟩,(R (R Z2221 u108 108) u123 123),(R u57 Z2949 57)⟩,⟨⟨Z481,(R (R Z4795 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1331 u25 25),(R (R (R (R Z7178 u13 13) u34 34) u77 77) u98 98),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R Z2430 u103 103),(R u128 Z3292 128)⟩,⟨⟨Z710,Z5029,Z710,Z710⟩,⟨Z1548,Z7438,Z1548,Z1548⟩,(R u36 Z2650 36),Z3548⟩,⟨⟨(R Z906 u22 22),Z5331,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z7757 u34 34) u98 98),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2813,Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4733 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u85 85),(R (R Z6928 u13 13) u77 77),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u44 Z2239 44),(R u121 Z2982 121)⟩,⟨⟨Z506,(R (R Z4814 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1387 91),(R (R Z7252 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u128 Z2464 128),(R u128 Z3308 128)⟩,⟨⟨Z755,(R Z5090 u22 22),Z755,Z755⟩,⟨(R u91 Z1586 91),Z7513,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u36 Z2666 36),Z3620⟩,⟨⟨Z931,(R Z5478 u22 22),Z931,Z931⟩,⟨(R u101 Z1933 101),Z7840,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z2856 u103 103),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z4753 u8 8) u22 22) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1196 u85 85),(R (R Z6996 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2341,Z3158⟩,⟨⟨Z565,(R (R Z4847 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1426 91),(R (R Z7311 u13 13) u77 77),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2554,Z3375⟩,⟨⟨Z787,Z5116,Z787,Z787⟩,⟨Z1640,(R (R Z7646 u34 34) u98 98),Z1640,Z1640⟩,Z2700,Z3752⟩,⟨⟨(R u91 Z980 91),Z5799,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1974 37),(R u128 Z2887 128),(R (R Z4026 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R (R Z6819 u34 34) u98 98),Z1028,Z1028⟩,(R Z2166 u108 108),(R u57 Z2923 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4777 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1242,(R (R Z7131 u34 34) u98 98),Z1242,Z1242⟩,Z2392,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z683,Z4917,Z683,Z683⟩,⟨Z1513,(R (R Z7374 u13 13) u77 77),Z1513,Z1513⟩,Z2627,Z3491⟩,⟨⟨(R Z828 u72 72),Z5179,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7736 u34 34) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2796,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z6902,Z1132,Z1132⟩,(R u44 Z2226 44),(R u57 Z2953 57)⟩,⟨⟨Z488,(R (R (R Z4799 u8 8) u22 22) u72 72),Z488,Z488⟩,⟨Z1350,Z7193,Z1350,Z1350⟩,Z2435,(R u128 Z3296 128)⟩,⟨⟨Z714,Z5059,Z714,Z714⟩,⟨Z1553,(R (R Z7447 u34 34) u98 98),Z1553,Z1553⟩,Z2654,Z3566⟩,⟨⟨Z913,Z5403,Z913,Z913⟩,⟨(R u37 Z1885 37),(R (R Z7763 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2827,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4738 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z6936 u34 34) u98 98),Z1148,Z1148⟩,(R u44 (R u36 Z2243 36) 44),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z510,(R (R Z4822 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1395 27),Z7259,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u128 Z2471 128),(R u128 Z3312 128)⟩,⟨⟨Z760,(R Z5098 u22 22),Z760,Z760⟩,⟨(R u91 Z1596 91),(R (R Z7525 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2680,Z3670⟩,⟨⟨Z935,(R Z5500 u22 22),Z935,Z935⟩,(R u101 Z1940 101),Z2860,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4757 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1200 u85 85),Z7004,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2350 u38 38),(R Z3180 u64 64)⟩,⟨⟨(R u44 Z583 44),(R (R Z4869 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1446,(R (R (R (R Z7343 u13 13) u34 34) u77 77) u98 98),Z1446,Z1446⟩,Z2574,Z3382⟩,⟨⟨(R Z799 u8 8),Z5129,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1646,(R (R Z7650 u34 34) u98 98),Z1646,Z1646⟩,(R u101 Z2729 101),Z3780⟩,⟨⟨Z1001,Z5853,Z1001,Z1001⟩,Z2051,Z2891,(R (R Z4035 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21799 ok21799)
