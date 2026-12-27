import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 130304812916909) (lf 7084324429206577840156) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 9445777882225291624468) (lf 7449747535) (lf 7449747535)) (lf 7315726417)) (node (node (lf 7379454317793297612932) (lf 17046790270) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515687) (lf 8412616116499787612212) (lf 1515687) (lf 1515687)) (node (lf 1126021967399051474) (lf 8117450194722365145136) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 16980599019)) (node (node (lf 10671546503) (lf 954865384912748602) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138605) (lf 120955406614536) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 9445795923012080205892) (lf 15504023779) (lf 15504023779)) (lf 70927023808609)) (node (node (lf 15101075609) (lf 95668786282536) (lf 15101075609) (lf 15101075609)) (node (lf 11953940565910847266882) (lf 114358739402766) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 136904835915945) (lf 3326235))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 8412724189696705167388) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 120958896275516) (lf 1728595) (lf 1728595)) (lf 1007715)) (node (node (lf 1216014782356905990) (lf 900805696709787676) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953526453) (lf 9150611991234194735176) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 8781641067768174051376) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658288700)) (node (node (lf 3959676957) (lf 1026930679290298440) (lf 3959676957) (lf 3959676957)) (node (lf 4362592303) (lf 8117234002149041668108) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 8707863110767084290118) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002337)) (node (node (lf 11342766215) (lf 102266661453876) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 9445615749340171108366) (lf 127008023060679) (lf 127008023060679)) (lf 876643) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 3288719401) (lf 8412580081105698816040) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785941) (lf 127556637229126) (lf 121510330785941) (lf 121510330785941)) (lf 8389566549)) (node (node (lf 46730922074131) (lf 878307491728326696) (lf 46730922074131) (lf 46730922074131)) (node (lf 16778772667) (lf 107761266884616) (lf 16778772667) (lf 16778772667)) (node (lf 105785658228184424664121374) (lf 130854501072956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527037)) (node (node (lf 51131384569877) (lf 1135032463510175844) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325167) (lf 8117414146134136815628) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 127558113624156) (lf 128108608643271) (lf 128108608643271)) (lf 3227907)) (node (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 114359142055956) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639781) (lf 3342663))) (node (node (node (lf 11208351879) (lf 12886040640) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460931514421) (lf 9298023798844391161900) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976631495) (lf 130856648556636) (lf 122609976631495) (lf 122609976631495)) (lf 1693423836756607080)) (node (node (lf 117110136316053) (lf 1144021519279570988) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311917) (lf 8117414143935113560072) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313297) (lf 122058944790596) (lf 70925010313297) (lf 70925010313297)) (lf 141304358887647)) (node (node (lf 10671546511) (lf 109961632350236) (lf 10671546511) (lf 10671546511)) (node (lf 12953559217) (lf 8560280119092047478796) (lf 12953559217) (lf 12953559217)) (node (lf 7047274569) (lf 9445804944504986124382) (lf 7047274569) (lf 7047274569)) (lf 3162383)) (node (node (lf 7181131811) (lf 136354743648356) (lf 7181131811) (lf 7181131811)) (node (lf 1044949476249747592) (lf 8117450179329202356244) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140203773452463) (lf 3473751)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 129754989985965) (lf 7084387479601361141788) (lf 129754989985965) (lf 129754989985965)) (node (lf 5302181903) (lf 103365904662576) (lf 5302181903) (lf 5302181903)) (lf 7315529777)) (node (node (lf 1171595) (lf 878294296514854936) (lf 1171595) (lf 1171595)) (node (lf 1368215) (lf 9150539925943575281722) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 9445615768031868780592) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731)) (node (node (lf 13745439023113) (lf 1135009370007896122) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472877) (lf 130851011411976) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 8560226107782356140102) (lf 15504007331) (lf 15504007331)) (lf 70927023611969)) (node (node (lf 123158188507292) (lf 125355600674856) (lf 123158188507292) (lf 123158188507292)) (node (lf 125908377215173) (lf 129751902421006) (lf 125908377215173) (lf 125908377215173)) (lf 128108474212521) (lf 3457321))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 8486529180390187106332) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 108864805060676) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 86871016292486) (lf 1116999920441557020) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526441) (lf 9372081013107238862932) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329564) (lf 8781713125362212110384) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224768221)) (node (node (lf 1270064576834289692) (lf 1035944475614822484) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 8523341883) (lf 107761535320076) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079493) (lf 8781713137456840015942) (lf 134706081079493) (lf 134706081079493)) (lf 141304358772929)) (node (node (lf 11745419399) (lf 138550545711156) (lf 11745419399) (lf 11745419399)) (node (lf 1035937878814244998) (lf 122055320911886) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16846266603) (lf 3408193))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 9150485872852442087464) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206549) (lf 122059750096976) (lf 134705007206549) (lf 134705007206549)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 1116999921246863400) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026781) (lf 120955406614536) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 8560289152679581302844) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131196)) (node (node (lf 14832345237) (lf 1144040762276560998) (lf 14832345237) (lf 14832345237)) (node (lf 70922862567473) (lf 108861046964236) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526599) (lf 127558247841886) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 128105521225897) (lf 116561655005256) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 129752305074196) (lf 110514274869385) (lf 110514274869385)) (lf 138554371817700) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859493557) (lf 9150593961442522431532) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211594469526) (lf 129757942218856) (lf 118211594469526) (lf 118211594469526)) (lf 141303956283625)) (node (node (lf 7822230220957885309074) (lf 1116999921649516590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723570810909) (lf 7674728314962298044424) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 140750642741316) (lf 123710025212113) (lf 123710025212113)) (lf 140203773386943)) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 9445732841830971326476) (lf 141300197695665) (lf 141300197695665)) (lf 8121032805) (lf 3326223)) (node (node (lf 1342130966965354530) (lf 8412616101106624823320) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 8117459186528457113620) (lf 745539) (lf 745539)) (lf 139654017630382) (lf 3195229)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1062952877965025420) (lf 9297996768450533867548) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 1441840) (lf 1712209) (lf 1712209)) (lf 8657707057)) (node (node (lf 147337511141389) (lf 1035935126880305176) (lf 147337511141389) (lf 147337511141389)) (node (lf 3825639465) (lf 9298113881832055013440) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 120958090969136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 10268893333) (lf 963877535526600768) (lf 10268893333) (lf 10268893333)) (node (lf 139100905906333) (lf 8781713103371979554824) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430971973) (lf 122059079008326) (lf 59930430971973) (lf 59930430971973)) (lf 8658067553)) (node (node (lf 811043) (lf 102266124582956) (lf 811043) (lf 811043)) (node (lf 954873085387358340) (lf 7231916388498450808846) (lf 954873085387358340) (lf 954873085387358340)) (lf 1049465172316979368) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 9298275991627431346204) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 122058944790596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795)) (node (node (lf 1204243) (lf 878300893987373086) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 9371981942711529554020) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 108864268189756) (lf 1826911) (lf 1826911)) (lf 139105067049149)) (node (node (lf 1946329101) (lf 1035945575126450262) (lf 1946329101) (lf 1946329101)) (node (lf 12953575611) (lf 140746884644876) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004484) (lf 129756331606096) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 141303956119745)) (node (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 8560280120191559106574) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 3178821))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783081) (lf 9298194933431208296488) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364884) (lf 140751448047696) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114357)) (node (node (lf 83418980840616371656237074) (lf 878300894926897196) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723570860085) (lf 130851011411976) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008928926708973726) (lf 8560181070686570725444) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445872510601273245884)) (node (node (lf 103914386137229) (lf 85772107743256) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664571351088) (lf 114358605185036) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1044962122311188646) (lf 129757942218856) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227913)) (node (node (lf 1044936280432255142) (lf 123159530176596) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035269) (lf 8117360107336654782484) (lf 128107132035269) (lf 128107132035269)) (lf 138554371768492) (lf 3211601))) (node (node (node (lf 9740205143286557491204) (lf 15033983072) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134152768102548) (lf 9150620983040286703660) (lf 134152768102548) (lf 134152768102548)) (node (lf 6376104027) (lf 140753461313646) (lf 6376104027) (lf 6376104027)) (lf 140754200461496)) (node (node (lf 2080579607) (lf 900827139937992756) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187765) (lf 108860778528776) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321425) (lf 9445723865418042146884) (lf 15101321425) (lf 15101321425)) (lf 1153061708313116862)) (node (node (lf 12953313437) (lf 94568603549726) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 81373390077966) (lf 565315) (lf 565315)) (lf 66527500738601) (lf 3408153)) (node (node (lf 7315267629) (lf 9297870667660967264284) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 122055723565076) (lf 1794243) (lf 1794243)) (lf 7449976881) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 8412670146501176623132) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097864) (lf 130853695766576) (lf 15034097864) (lf 15034097864)) (lf 13577380158383141290032)) (node (node (lf 94567463469188) (lf 878296495806578716) (lf 94567463469188) (lf 94567463469188)) (node (lf 8120705081) (lf 9298276011418640646208) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 130853695766576) (lf 123709890978005) (lf 123709890978005)) (lf 70926889361469)) (node (node (lf 12416393365) (lf 1116999922857476160) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401632412) (lf 6493920523659648335884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134568226422340206660) (lf 140750776959046) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 8658034753)) (node (node (lf 6912548903) (lf 136350985551916) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768226848834) (lf 8781496933888400261134) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7449976939) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 9150539910550412492830) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 114362497499206) (lf 51132995510293) (lf 51132995510293)) (lf 8121131109)) (node (node (lf 14161191059) (lf 1134993976845107230) (lf 14161191059) (lf 14161191059)) (node (lf 12752224443) (lf 6493920521460625080328) (lf 12752224443) (lf 12752224443)) (node (lf 69825498701855) (lf 120958896275516) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653533)) (node (node (lf 6241361933) (lf 1135030264486920288) (lf 6241361933) (lf 6241361933)) (node (lf 12819325103) (lf 8117360102938608271372) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 8781650092559614853200) (lf 61029942616135) (lf 61029942616135)) (lf 1157564758855778496)) (node (node (lf 10920940896786848227366) (lf 138550948364346) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 44535120453641) (lf 96766955749396) (lf 44535120453641) (lf 44535120453641)) (lf 8389501029) (lf 3342661))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 9297969755648862617644) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 1933420) (lf 1761367) (lf 1761367)) (lf 16443547861)) (node (node (lf 117108525670547) (lf 1026927928967725100) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738221977645) (lf 8191147077034557440008) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 8560226106682844512324) (lf 1843297) (lf 1843297)) (lf 14093889002892771967038)) (node (node (lf 990895282651824268) (lf 94568469331996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197744817) (lf 129751768203276) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274597) (lf 140753327095916) (lf 7047274597) (lf 7047274597)) (lf 3244301)) (node (node (lf 3154485283) (lf 126458870415456) (lf 3154485283) (lf 3154485283)) (node (lf 1044949476249747652) (lf 103364025614356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8523735087) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 16644137080) (lf 110512261243017) (lf 110512261243017)) (node (lf 516135) (lf 8412616113201252728878) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 8191201142220318539824) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 10268893319) (lf 1116999922052169780) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021045) (lf 9445624753240890982408) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 8707908145663846449220) (lf 17248821469) (lf 17248821469)) (lf 8658083965)) (node (node (lf 15101075615) (lf 136350046027806) (lf 15101075615) (lf 15101075615)) (node (lf 1728707) (lf 96766553096206) (lf 1728707) (lf 1728707)) (lf 136904835916005) (lf 3195163)) (node (node (lf 33538393350157) (lf 9150341751067296202780) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925259) (lf 140747421515796) (lf 1925259) (lf 1925259)) (lf 8657952849) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 6862999529118679597084) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 8781713109969049321492) (lf 5436465167) (lf 5436465167)) (lf 7315726385)) (node (node (lf 900812294652502150) (lf 17047249022) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515671) (lf 9298023806540972556346) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 8560172052492199690288) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138589) (lf 122054918258696) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 9445804930211334963268) (lf 15772459235) (lf 15772459235)) (lf 70927023808577)) (node (node (lf 105563720745112) (lf 102265856147496) (lf 105563720745112) (lf 105563720745112)) (node (lf 11953868501719538221060) (lf 1163278) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 128108608430249) (lf 3375401))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 9150593952646429409308) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 127555966140476) (lf 5839167571) (lf 5839167571)) (lf 811091)) (node (node (lf 1216014783430647814) (lf 954870333855924252) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416622761) (lf 9150620998433449492552) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 8781650074967428808752) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672121417788)) (node (node (lf 6107160605) (lf 1035937878545055816) (lf 6107160605) (lf 6107160605)) (node (lf 4362592287) (lf 9445399575458545303564) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 8781650087062056714310) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002305)) (node (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 127007083520135) (lf 114358739402766) (lf 127007083520135) (lf 127007083520135)) (lf 1007723) (lf 3277117))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 7822320299542938452008) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 140750776959046) (lf 117112149942421) (lf 117112149942421)) (lf 8389566517)) (node (node (lf 46731190509587) (lf 954870334661230632) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 140750105870396) (lf 123710025195735) (lf 123710025195735)) (lf 139104664395965)) (node (node (lf 51131384569869) (lf 1144039662764933220) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325151) (lf 8560136003903971360780) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 129757136912476) (lf 131407277777095) (lf 131407277777095)) (lf 3252619)) (node (node (lf 128104984289447) (lf 136352327729216) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 1212436) (lf 57729796874249) (lf 57729796874249)) (lf 130307900350637) (lf 3162443))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966136852) (lf 9371810775139363586092) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122609976533143) (lf 140752253354076) (lf 122609976533143) (lf 122609976533143)) (lf 13872528070710125199416)) (node (node (lf 117110136348821) (lf 878300895061114926) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723839311901) (lf 8560136001704948105224) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695248) (lf 127556503011396) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304358887615)) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 141300197728433) (lf 8781641047976964751372) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274537) (lf 8781713156148537688168) (lf 7047274537) (lf 7047274537)) (lf 3211535)) (node (node (lf 1342104577880981538) (lf 136354877866086) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1044949476249731208) (lf 8707745989688981749780) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139654017663206) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 129754184654988) (lf 8264979100320919928860) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 107763951239216) (lf 7449862223) (lf 7449862223)) (lf 8657903697)) (node (node (lf 1155085) (lf 878297595049787416) (lf 1155085) (lf 1155085)) (node (lf 104465954029718) (lf 8486529196882861523002) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725987057693) (lf 108863462883376) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 1144021520219095098) (lf 31337759285257) (lf 31337759285257)) (node (lf 103915996946589) (lf 140746616209416) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772442787) (lf 8707800060372300988486) (lf 15772442787) (lf 15772442787)) (lf 8658067577)) (node (node (lf 123158188507288) (lf 136350717116456) (lf 123158188507288) (lf 123158188507288)) (node (lf 117111478853765) (lf 130851414065166) (lf 117111478853765) (lf 117111478853765)) (lf 136904835670185) (lf 3162411))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 9150611967044938924060) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 114362363281476) (lf 14698602707) (lf 14698602707)) (lf 2007251)) (node (node (lf 95667109314694) (lf 1135014318951071772) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526425) (lf 9372063005305799114848) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520860) (lf 107764756545596) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224768189)) (node (node (lf 1270064576834273298) (lf 1117009268907638868) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 4228243487) (lf 1146892) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229124) (lf 120960238452816) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304224751841)) (node (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 127552879132686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943843) (lf 3440961))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681343016) (lf 8486529186987256873000) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704470204565) (lf 127557308317776) (lf 134704470204565) (lf 134704470204565)) (lf 16980582645)) (node (node (lf 46732801187861) (lf 1135014319756378152) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 122054918258696) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 8707908141265799938108) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345000124)) (node (node (lf 12684861581) (lf 1135043458626453624) (lf 12684861581) (lf 12684861581)) (node (lf 96718788228421268288241712) (lf 8117459182130410602508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 129757271130206) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 128104984289417) (lf 125357748158536) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 130851816718356) (lf 128107132035271) (lf 128107132035271)) (lf 130307833233580) (lf 3293515))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 103366442524820) (lf 9371954890327439704108) (lf 103366442524820) (lf 103366442524820)) (node (lf 122060220711062) (lf 130857453863016) (lf 122060220711062) (lf 122060220711062)) (lf 141303956185273)) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570745373) (lf 107761266884616) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490653) (lf 8560280149878373056580) (lf 141302345490653) (lf 141302345490653)) (lf 1153061709118554334)) (node (node (lf 122606218043535) (lf 138548935098396) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559289) (lf 8707908114877520871436) (lf 17248559289) (lf 17248559289)) (lf 7047258185) (lf 3227925)) (node (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 114359142055956) (lf 876611) (lf 876611)) (lf 7449976937) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 9371783744745506291740) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 120958090969136) (lf 6510223433) (lf 6510223433)) (lf 13577380159482921549904)) (node (node (lf 1206988891270258692) (lf 1116999920173121560) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3825639449) (lf 9371900858127027437632) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 122057602613296) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084401006900703232156) (lf 6493893502061884063756) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745918533) (lf 127556637229126) (lf 64328745918533) (lf 64328745918533)) (lf 8658067521)) (node (node (lf 15167963299) (lf 105564659515436) (lf 15167963299) (lf 15167963299)) (node (lf 1026930679425286276) (lf 103363622961166) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1117020816129196200) (lf 3309873))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1071953480082833550) (lf 9372062967922403770396) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 129755526299716) (lf 1744981) (lf 1744981)) (lf 137455329886418)) (node (node (lf 172051) (lf 864777999202385950) (lf 172051) (lf 172051)) (node (lf 16711622809) (lf 76974940848136) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 8117459208518689669180) (lf 53332690034719) (lf 53332690034719)) (lf 141304224719085)) (node (node (lf 4093878293) (lf 1144031966183538774) (lf 4093878293) (lf 4093878293)) (node (lf 12953575599) (lf 6936768482219049484300) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 130855843250256) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1157564759124410592)) (node (node (lf 26940786663433) (lf 125356808634426) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 8781641049076476379150) (lf 57729259987013) (lf 57729259987013)) (lf 7315742821) (lf 3195205))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (node (lf 106114751766697) (lf 9371981909726180720680) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 1802332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980549861)) (node (node (lf 83418980840616371454885892) (lf 878304193461829676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064438813) (lf 140746616209416) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621479582) (lf 8781541999571487998020) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 2089087)) (node (node (lf 121506572181645) (lf 123155503644696) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 120955675049996) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071984270166769830) (lf 130857453863016) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326217)) (node (node (lf 1044931881915957384) (lf 136353669906516) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455598217) (lf 8707655917696434176020) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 3244369))) (node (node (node (lf 9740205152082650513412) (lf 15302418532) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134153036538004) (lf 9298276000423524368428) (lf 134153036538004) (lf 134153036538004)) (node (lf 761947) (lf 7231970450385677025328) (lf 761947) (lf 761947)) (lf 136905574121656)) (node (node (lf 5838675991) (lf 1008913530995081268) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187757) (lf 8117459179931387346952) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 8560289157077627813956) (lf 17248821471) (lf 17248821471)) (lf 1148555359906676926)) (node (node (lf 15100797085) (lf 102265185058846) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 6493920524759159963662) (lf 581699) (lf 581699)) (lf 8121032777) (lf 3490073)) (node (node (lf 4094009357) (lf 9371657643955939688476) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 127553281785876) (lf 1925315) (lf 1925315)) (lf 8657952873) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 9150539909450900865052) (lf 3154436111) (lf 3154436111)) (node (lf 1712328) (lf 107764756545596) (lf 1712328) (lf 1712328)) (lf 1007733)) (node (node (lf 94568470126730) (lf 878300893853155356) (lf 94568470126730) (lf 94568470126730)) (node (lf 3825541145) (lf 9372062987713613070400) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 140749300564016) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093)) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298010295745849426076) (lf 6936642381429482881036) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777348) (lf 8191345269503022563398) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 70926620958785)) (node (node (lf 6912598055) (lf 138550008840236) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 107761669537806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8255283307) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 7379535391378320605224) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1622086) (lf 64327135043605) (lf 64327135043605)) (lf 8121131093)) (node (node (lf 115458788458643) (lf 1144021518340046878) (lf 115458788458643) (lf 115458788458643)) (node (lf 137451705696443) (lf 81372987424776) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825364418591) (lf 122058407919676) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653501)) (node (node (lf 6241624093) (lf 1144037463741677664) (lf 6241624093) (lf 6241624093)) (node (lf 12819325087) (lf 8191147079233580695564) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567371814) (lf 8707908152260916215888) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 1157563659344150720)) (node (node (lf 10920940892388331929608) (lf 139650460008506) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729259986953) (lf 103364025614356) (lf 57729259986953) (lf 57729259986953)) (lf 7315693613) (lf 3162439))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (node (lf 105564995961000) (lf 7084387488397454164012) (lf 105564995961000) (lf 105564995961000)) (node (lf 52232641470535) (lf 1949806) (lf 52232641470535) (lf 52232641470535)) (lf 16443547829)) (node (node (lf 117110136283283) (lf 1035935128222482476) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738221977629) (lf 8707655911099364409352) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051153) (lf 8707800059272789360708) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 130851279847436) (lf 17248559295) (lf 17248559295)) (node (lf 66527500755045) (lf 140753461313646) (lf 66527500755045) (lf 66527500755045)) (lf 3260685)) (node (node (lf 3959791651) (lf 136354475212896) (lf 3959791651) (lf 3959791651)) (node (lf 936859236700815496) (lf 8117414150532183326740) (lf 936859236700815496) (lf 936859236700815496)) (lf 61030076833839) (lf 3359063))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 319511) (lf 7084387492795500675124) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 7305793455477668479024) (lf 16846135515) (lf 16846135515)) (lf 8389615675)) (node (node (lf 14429659287) (lf 1144021519816441908) (lf 14429659287) (lf 14429659287)) (node (lf 103916399599773) (lf 114358336749576) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821457) (lf 8781695121958818873412) (lf 17248821457) (lf 17248821457)) (lf 70927023841377)) (node (node (lf 12953297049) (lf 138549069316126) (lf 12953297049) (lf 12953297049)) (node (lf 1859779) (lf 103363622961166) (lf 1859779) (lf 1859779)) (lf 128108608659657) (lf 3244315)) (node (node (lf 59926672416781) (lf 9297915703657241051164) (lf 59926672416781) (lf 59926672416781)) (node (lf 128657491771530) (lf 9445723839029763080212) (lf 128657491771530) (lf 128657491771530)) (lf 8657952817) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 130304812884109) (lf 7084360458003596869660) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 9445795896623801139220) (lf 6375989319) (lf 6375989319)) (lf 8657936465)) (node (node (lf 900812294652502148) (lf 878287699444989976) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564839) (lf 8412670162993851039802) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 8707746005082144538672) (lf 53332555817045) (lf 53332555817045)) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 127552476479496) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 114362497499206) (lf 15369789603) (lf 15369789603)) (lf 8658083937)) (node (node (lf 123155906789528) (lf 105564391079976) (lf 123155906789528) (lf 123155906789528)) (node (lf 11953940559313576148996) (lf 120955809267726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136904835899593) (lf 3408169))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 9298167905236374257692) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 129754989428796) (lf 14430150867) (lf 14430150867)) (lf 1666398940121808978)) (node (node (lf 1216014783430770703) (lf 963877533110681628) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9298167936022699835476) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 8707908134668730171440) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792886373586534460)) (node (node (lf 1270046982769180690) (lf 1135017070347386952) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 8523358271) (lf 96766418878476) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132933) (lf 8707908146763358076998) (lf 130307766132933) (lf 130307766132933)) (lf 141304358969569)) (node (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789314) (lf 8117504219226196017166) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040960235) (lf 3350935))) (node (node (node (lf 13221568645) (lf 1138755) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 8412616109902717845544) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206597) (lf 1704016) (lf 134705007206597) (lf 134705007206597)) (lf 7852564565)) (node (node (lf 29139004497941) (lf 1026927928699289640) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026805) (lf 114358336749576) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 8560280145480326545468) (lf 140202833862871) (lf 140202833862871)) (lf 139104127525053)) (node (node (lf 10537312397) (lf 1117019164512288870) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588751483038) (lf 107761535320076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777063) (lf 130856648556636) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 120956211920916) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639725) (lf 3195211))) (node (node (node (lf 13355901063) (lf 13422911560) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460663054356) (lf 8412616112101741101100) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 122060220809414) (lf 129757271130206) (lf 122060220809414) (lf 122060220809414)) (lf 1693423836756607032)) (node (node (lf 6641530511650192507012) (lf 878307492130979886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661785629) (lf 8781496930589865377800) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337444088922204) (lf 129755526299716) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358756543)) (node (node (lf 12819095695) (lf 123155772080156) (lf 12819095695) (lf 12819095695)) (node (lf 17248559293) (lf 9445723834631716569100) (lf 17248559293) (lf 17248559293)) (lf 66527500755017) (lf 3244303)) (node (node (lf 1342130966160048162) (lf 139654620758136) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 8781532965983954173972) (lf 745551) (lf 745551)) (lf 131407344877742) (lf 3539287)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 1062952877965025420) (lf 8412553052910864777244) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 108863462883376) (lf 6375989263) (lf 6375989263)) (lf 8657903665)) (node (node (lf 147336437276676) (lf 878307490654584856) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515577) (lf 9298194943326812946490) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 114361021104176) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 1261038683667218452) (lf 900827140743299136) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100905971885) (lf 8707854069482969071624) (lf 139100905971885) (lf 139100905971885)) (node (lf 8634112179769926238370) (lf 8781587036667273412678) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590881)) (node (node (lf 123158188490904) (lf 139649252048936) (lf 123158188490904) (lf 123158188490904)) (node (lf 125907571875973) (lf 140747018862606) (lf 125907571875973) (lf 125907571875973)) (lf 1117020816129425608) (lf 3195179))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 9371972895929856196636) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 1605700) (lf 14430134419) (lf 14430134419)) (lf 2056419)) (node (node (lf 95668115988618) (lf 878296495940796446) (lf 95668115988618) (lf 95668115988618)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 8117450201319434911804) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253)) (node (node (lf 1270064576834289682) (lf 1135023667417153620) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 8523341871) (lf 120955675049996) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 122059750096976) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751809)) (node (node (lf 15503515783) (lf 109963645616186) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 129751902421006) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846282987) (lf 3522881))) (node (node (node (lf 882786900221427845) (lf 13087506460) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 97318524526761) (lf 9150611973642008690728) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364932) (lf 129756331606096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114405)) (node (node (lf 83417800140907063963435012) (lf 1144021519011135528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504365) (lf 127552476479496) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 7674737355146901635140) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513899808129212)) (node (node (lf 14832345229) (lf 1144050657881211000) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705601584) (lf 8781541968785162420236) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1071984270166999238) (lf 130856782774366) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3178761)) (node (node (lf 128105521160329) (lf 126457259802696) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 6936768486617095995412) (lf 114912455614601) (lf 114912455614601)) (lf 138554371817644) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 15033524320) (lf 22541666164743) (lf 22541666164743)) (node (lf 134153036562613) (lf 8486529189186280128556) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917328870719638) (lf 130857722298476) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200461544)) (node (node (lf 7822230220957683957892) (lf 878304193998700596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 95509714830349899919622172) (lf 8560172030501967134728) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 8707854102468317904964) (lf 15101321437) (lf 15101321437)) (lf 1153061709118554302)) (node (node (lf 999903581552427150) (lf 139648446742556) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17248559281) (lf 8781695091172493295628) (lf 17248559281) (lf 17248559281)) (lf 7047258153) (lf 3277077)) (node (node (lf 4094042157) (lf 8264852999531353325596) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 8117504222524730900500) (lf 876635) (lf 876635)) (lf 8657952877) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 3288719375) (lf 9298023790048298139676) (lf 3288719375) (lf 3288719375)) (node (lf 1513262256791076936) (lf 122057602613296) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 13577380159482921549872)) (node (node (lf 774704907278172292) (lf 1144021517937393688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639541) (lf 9150593972437638709312) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 127555160834096) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492573)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 9298023808194401697964) (lf 78074720927756) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280644) (lf 129755660517446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70926889394241)) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 8117414147233648443406) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1117020815994978472) (lf 3375413))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410574) (lf 9372080982320913285148) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995625029) (lf 130855037943876) (lf 51132995625029) (lf 51132995625029)) (lf 2007157)) (node (node (lf 5570207763) (lf 954870333990141982) (lf 5570207763) (lf 5570207763)) (node (lf 9150449853405299277976) (lf 78074452492296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 8191246184813662093372) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719069)) (node (node (lf 6241361941) (lf 1026943873429831776) (lf 6241361941) (lf 6241361941)) (node (lf 12953575583) (lf 7231916387398939181068) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611204) (lf 140751448047696) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 1157564759124410560)) (node (node (lf 31339370061833) (lf 126456320278586) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 8781650056275731136526) (lf 40136939708425) (lf 40136939708425)) (lf 8389501035) (lf 3227973))) (node (node (node (lf 4764852231) (lf 11543863340) (lf 4764852231) (lf 4764852231)) (node (lf 864788446912544936) (lf 6862999537914772619308) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9003002017000365523092) (lf 1818718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549845)) (node (node (lf 99516071190675) (lf 878307491996762156) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860077) (lf 96766150443016) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446814) (lf 9445624786226239815748) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14093889002893577404478)) (node (node (lf 121508719730837) (lf 86871887822876) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575613) (lf 122055186694156) (lf 12953575613) (lf 12953575613)) (node (lf 1071983720075411622) (lf 140753058660456) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178765)) (node (node (lf 1044936279962468488) (lf 138552693194836) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 8781442893991406600212) (lf 128106595131529) (lf 128106595131529)) (lf 8523735143) (lf 3260753))) (node (node (node (lf 92919001325703) (lf 15436177510) (lf 92919001325703) (lf 92919001325703)) (node (lf 516153) (lf 9372062976718496792620) (lf 516153) (lf 516153)) (node (lf 778331) (lf 103365904662576) (lf 778331) (lf 778331)) (lf 140754200363192)) (node (node (lf 5838725143) (lf 1026927929504596020) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 8191246156226359771144) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474257) (lf 8781650085962545086532) (lf 141302345474257) (lf 141302345474257)) (lf 2105473)) (node (node (lf 12953313433) (lf 116558836432926) (lf 12953313433) (lf 12953313433)) (node (lf 1614019) (lf 81373390077966) (lf 1614019) (lf 1614019)) (lf 8121032745) (lf 3522841)) (node (node (lf 7315365933) (lf 6862945485923151052828) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 129752305074196) (lf 1925339) (lf 1925339)) (lf 7449944145) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 8265105201110486532124) (lf 7449468943) (lf 7449468943)) (node (lf 1835217) (lf 108864268189756) (lf 1835217) (lf 1835217)) (lf 958563)) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 8412670170690432434248) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 8560280138883256778800) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658419804)) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 7231790286609372577804) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 8707854103567829532742) (lf 130307766132963) (lf 130307766132963)) (lf 8657838145)) (node (node (lf 11342766243) (lf 139649520484396) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 8560172033800502018062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 893035) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 7822257249148155150376) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 120959567364166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131061)) (node (node (lf 1220629) (lf 878300894658461736) (lf 1220629) (lf 1220629)) (node (lf 137451705696443) (lf 96766150443016) (lf 137451705696443) (lf 137451705696443)) (node (lf 105785658228184424664186958) (lf 127555966140476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224522429)) (node (node (lf 33537050976269) (lf 1035953271707844708) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 7231970430594467725324) (lf 17114325179) (lf 17114325179)) (node (lf 13208364209916567142438) (lf 8781695128555888640080) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3162371)) (node (node (lf 89464347826477860678582280) (lf 109964048269376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874309) (lf 107762072190996) (lf 57729796874309) (lf 57729796874309)) (lf 8389500973) (lf 3211591))) (node (node (node (lf 13355786375) (lf 12483387450) (lf 13355786375) (lf 13355786375)) (node (lf 105564995944616) (lf 9297996777246626889772) (lf 105564995944616) (lf 105564995944616)) (node (lf 1540282755446358038) (lf 2097280) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16443416757)) (node (node (lf 99516339658901) (lf 1116999921515298860) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311925) (lf 8781442887394336833544) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 8781587035567761784900) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985951)) (node (node (lf 2080563215) (lf 102265050841116) (lf 2080563215) (lf 2080563215)) (node (lf 106115557171377) (lf 140746884644876) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 8781650099156684619868) (lf 57731273498665) (lf 57731273498665)) (lf 3293453)) (node (node (lf 7181017123) (lf 138553498501216) (lf 7181017123) (lf 7181017123)) (node (lf 8560226109437932765320) (lf 8560136008302017871892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826438291503) (lf 3408215))) (node (node (node (lf 900803497552822404) (lf 16912572540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1396149973103722518) (lf 9297996781644673400884) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14967070931) (lf 7674728336952530599984) (lf 14967070931) (lf 14967070931)) (lf 8523833403)) (node (node (lf 10671546515) (lf 864793392365174842) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021037) (lf 8191291192222633558024) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 9445777908613570691140) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841345)) (node (node (lf 15100780697) (lf 139648580960286) (lf 15100780697) (lf 15100780697)) (node (lf 1613893) (lf 107761669537806) (lf 1613893) (lf 1613893)) (lf 128108608659625) (lf 3277083)) (node (node (lf 59927477723149) (lf 6641602571436743295004) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 8707863083279293595668) (lf 5436465223) (lf 5436465223)) (lf 7449747505) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 103365905588364) (lf 9297969746852769595420) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449731143) (lf 9445804903823055896596) (lf 7449731143) (lf 7449731143)) (lf 8657936433)) (node (node (lf 1155211) (lf 711652313336627224) (lf 1155211) (lf 1155211)) (node (lf 1564823) (lf 8486457139288823463994) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 8781532981377116962864) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 1253401) (lf 1116999922454822970) (lf 1253401) (lf 1253401)) (node (lf 106115557073053) (lf 129751499767816) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 8191291226307494019142) (lf 15772475619) (lf 15772475619)) (lf 8658083905)) (node (node (lf 1008911880251736216) (lf 109962437656616) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11953940565910645915652) (lf 127552879132686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835899561) (lf 3424553))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 131404458762415) (lf 9371954881531346681884) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 130854501072956) (lf 14698586323) (lf 14698586323)) (lf 2056437)) (node (node (lf 9961593105864873598982) (lf 1008913529384468508) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622837) (lf 9298185950421209350228) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 8781695110963702595632) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224768237)) (node (node (lf 1270064574955225106) (lf 1008922877850550356) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 4228341791) (lf 103363488743436) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644037) (lf 8781695123058330501190) (lf 134705812644037) (lf 134705812644037)) (lf 141304358969537)) (node (node (lf 15503515811) (lf 136351522422836) (lf 15503515811) (lf 15503515811)) (node (lf 963880284776317062) (lf 120955809267726) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726115) (lf 3375425))) (node (node (node (lf 10000375941) (lf 10201686040) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 8486403086197690269736) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 120960238452816) (lf 121510330671253) (lf 121510330671253)) (lf 7852564533)) (node (node (lf 46731190542357) (lf 1035935127954047016) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026797) (lf 1114120) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162911) (lf 8781641074365243818044) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131228)) (node (node (lf 12684861589) (lf 1135033563021803622) (lf 12684861589) (lf 12684861589)) (node (lf 1581121) (lf 8117450174931155845132) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 140752253354076) (lf 128108608413863) (lf 128108608413863)) (lf 3326211)) (node (node (lf 101716705222793) (lf 139650862661696) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 122055723565076) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590573) (lf 3244363))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447573) (lf 9150485875051465343020) (lf 103916265447573) (lf 103916265447573)) (node (lf 122060220809366) (lf 140752387571806) (lf 122060220809366) (lf 122060220809366)) (lf 1693419988130267192)) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570810925) (lf 7305793433487435923464) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337444088905808) (lf 130855037943876) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 140204578824415)) (node (node (lf 14966579343) (lf 125354795368476) (lf 14966579343) (lf 14966579343)) (node (lf 12953526449) (lf 8781650055176219508748) (lf 12953526449) (lf 12953526449)) (lf 66527500754985) (lf 3260687)) (node (node (lf 1342130966965370924) (lf 139654889193596) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 108861583835156) (lf 876623) (lf 876623)) (lf 139654017663150) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3506535) (lf 548899) (lf 548899)) (node (lf 129754989961356) (lf 9150422815860589019164) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449731087) (lf 114361021104176) (lf 7449731087) (lf 7449731087)) (lf 7047094321)) (node (node (lf 147337511018500) (lf 1008913529116033048) (lf 147337511018500) (lf 147337511018500)) (node (lf 4362543157) (lf 8412616123096857378880) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 8781587024572645507120) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 10330428896601853558792) (lf 954870336271843392) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905971869) (lf 8781641045777941495816) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 120959567364166) (lf 1876069) (lf 1876069)) (lf 70926889590849)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 6936768483318561112078) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1117020816129425576) (lf 3309867))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 855780697969049742) (lf 9150620974244193681436) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569875) (lf 120959433146436) (lf 14698569875) (lf 14698569875)) (lf 2056403)) (node (node (lf 783713206178758790) (lf 810734803673841694) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416524441) (lf 9298194966416557129828) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232471708) (lf 9445615774628938547260) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067180221)) (node (node (lf 1286173) (lf 1144030866671910996) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 129751768203276) (lf 8523341855) (lf 8523341855)) (node (lf 1062977070778040516) (lf 127557308317776) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 141304224555201)) (node (node (lf 8486285992611741450374) (lf 116560715481146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 130851414065166) (lf 1646665) (lf 1646665)) (lf 1126030764565946594) (lf 3547567))) (node (node (node (lf 1105927) (lf 10604339230) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 9150620980841263448104) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 130855843250256) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712114389)) (node (node (lf 83418980732527781374738436) (lf 878297596391964716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504349) (lf 129751499767816) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621479638) (lf 108864805060676) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9335178535360133824700)) (node (node (lf 14832607389) (lf 1144052856904466556) (lf 14832607389) (lf 14832607389)) (node (lf 11806492703664705568816) (lf 9445624755439914237964) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1071984270166999206) (lf 140752387571806) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211529)) (node (node (lf 828759099802173576) (lf 138551887888456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128106595147913) (lf 96766955749396) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930598572) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 15033172035) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675520925844) (lf 9150611975841031946284) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1794139) (lf 140753327095916) (lf 1794139) (lf 1794139)) (lf 1153058410180968632)) (node (node (lf 7822230220957885309060) (lf 878307492533633076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 95509714816837451367415836) (lf 7674737322161552801800) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490641) (lf 8781641078763290329156) (lf 141302345490641) (lf 141302345490641)) (lf 1153061709118423230)) (node (node (lf 10671595673) (lf 92369580261406) (lf 10671595673) (lf 10671595673)) (node (lf 9445602264933595545776) (lf 9445804899425009385484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66527500738633) (lf 3375385)) (node (node (lf 3288702989) (lf 8412426952121298173980) (lf 3288702989) (lf 3288702989)) (node (lf 1486246157188972610) (lf 120956211920916) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7449976913) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 7822320292945868685340) (lf 7449485359) (lf 7449485359)) (node (lf 15034097864) (lf 129754184122416) (lf 15034097864) (lf 15034097864)) (lf 13577380159482652917808)) (node (node (lf 85771370446980) (lf 878288799225069596) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362543145) (lf 9371954901322555981888) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 129754184122416) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492541)) (node (node (lf 10268876937) (lf 1035935129564659776) (lf 10268876937) (lf 10268876937)) (node (lf 9298023808194401697948) (lf 9445372553860781031436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418583777378) (lf 130855172161606) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 8658034785)) (node (node (lf 3154452519) (lf 123156845821996) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 8560136005003482988558) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715618958) (lf 7822176178857304195102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045637) (lf 140750642741316) (lf 64327672045637) (lf 64327672045637)) (lf 8389599349)) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 499771) (lf 81372987424776) (lf 499771) (lf 499771)) (node (lf 53332690001951) (lf 114361826410556) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719037)) (node (node (lf 4093878285) (lf 1117015865977405536) (lf 4093878285) (lf 4093878285)) (node (lf 17114341567) (lf 96766418878476) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8560280156475442823248) (lf 1892455) (lf 1892455)) (lf 1157564759124213952)) (node (node (lf 57727649128457) (lf 136351925076026) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 8781695092272004923406) (lf 57729796874311) (lf 57729796874311)) (lf 68726792478821) (lf 3260741))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 97318457409704) (lf 7084360466799689891884) (lf 97318457409704) (lf 97318457409704)) (node (lf 1098999269653250196) (lf 1900648) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980549813)) (node (node (lf 99516339626131) (lf 1008913530458210348) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 8117360100739585015816) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088606) (lf 114362363281476) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14093889002893577273406)) (node (node (lf 121508719730829) (lf 92369446043676) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575601) (lf 127552744914956) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841)) (lf 3195149)) (node (node (lf 1044936280432255112) (lf 139652339056726) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 7231970434992514236436) (lf 128107132035209) (lf 128107132035209)) (lf 7449927727) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (node (lf 466983) (lf 9372080991117006307372) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 8117414165925346115632) (lf 14967087323) (lf 14967087323)) (lf 2056315)) (node (node (lf 10671562903) (lf 1035935128759353396) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665309) (lf 8560181037701221892104) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305041) (lf 9445732872617296904260) (lf 15101305041) (lf 15101305041)) (lf 70927023841401)) (node (node (lf 15100797081) (lf 123155906297886) (lf 15100797081) (lf 15100797081)) (node (lf 1630403) (lf 8707529813608332689422) (lf 1630403) (lf 1630403)) (lf 7047028777) (lf 3162395)) (node (node (lf 7315234829) (lf 8486258964412544385052) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 130851816718356) (lf 1794187) (lf 1794187)) (lf 7449944113) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 9371909845535072895004) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034097864) (lf 1540156) (lf 15034097864) (lf 15034097864)) (lf 958547)) (node (node (lf 1215997190170861574) (lf 878307490923020316) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8120639513) (lf 8486529204579442917448) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 8707854091473201627184) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419772)) (node (node (lf 828746454143238280) (lf 1008916280780783688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592315) (lf 81373255860236) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 8781641079862801956934) (lf 128108474425541) (lf 128108474425541)) (lf 141304359002361)) (node (node (lf 11745435815) (lf 102266258800686) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 8781532962685419290638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909419) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 3288719405) (lf 9297996775047603634216) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 122059079008326) (lf 121510330785989) (lf 121510330785989)) (lf 8389566565)) (node (node (lf 15944596496403) (lf 878304193193394216) (lf 15944596496403) (lf 15944596496403)) (node (lf 16778756283) (lf 103363220307976) (lf 16778756283) (lf 16778756283)) (node (lf 105784551419033653416149022) (lf 129754989428796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 51129237020685) (lf 1117018065000661092) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819226783) (lf 103363488743436) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 122060555403356) (lf 131407277777123) (lf 131407277777123)) (lf 3195139)) (node (node (lf 10920940896786848227336) (lf 117660629778496) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 44535120437257) (lf 108861583835156) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590572) (lf 3227975))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 9150449846254446313516) (lf 1482805) (lf 1482805)) (node (lf 1540278906820018198) (lf 129757136912476) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 9298276040562678857908)) (node (node (lf 99516071190661) (lf 1135014320024813612) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738221912093) (lf 103363220307976) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329681) (lf 120959433146436) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985919)) (node (node (lf 6375596047) (lf 105563585773596) (lf 6375596047) (lf 6375596047)) (node (lf 12953559225) (lf 8191345237617185357836) (lf 12953559225) (lf 12953559225)) (node (lf 8121032807) (lf 8781695135152958406748) (lf 8121032807) (lf 8121032807)) (lf 3326221)) (node (node (lf 7181131821) (lf 139653010145376) (lf 7181131821) (lf 7181131821)) (node (lf 1044945627757707400) (lf 107762072190996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407411994799) (lf 3424599))) (node (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 107763951239216) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 8560226073697495678984) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 8781713136357328388164) (lf 6913040483) (lf 6913040483)) (lf 8658083961)) (node (node (lf 15101075613) (lf 94569274638376) (lf 15101075613) (lf 15101075613)) (node (lf 55531042054213) (lf 108861181181966) (lf 55531042054213) (lf 55531042054213)) (lf 136904835915977) (lf 3293467)) (node (node (lf 103915728511117) (lf 6862963500321660567580) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 8707908119275567382548) (lf 6376005711) (lf 6376005711)) (lf 8657936489) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p24718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc47e4e418b5a16ac31940ad811202b2686ce41099d341e3ec8d0d0816341a3ecc40107fe348a3b8c7710fb13a1e27b84189d0b13c420e4e5189e63942741c6e909a53a0637085e69cff1a1415d4e7d86f618ca73dc041012d39e626e84929cef13ec20e4e75822e01f2739c4f7083939c608c828a9cdf0dd41e98bcc9cdb015c6e54e6b875e1062734c4ef08391e8e40a87a28ebf1e943af47e990661fa272ec0891cba004c0544e6788ee134a732c4770dc213ac2694e638caa1b22730c1370121397e0448057015139760448e5b829a025a72cc035011d395e0a7818c9cab00d4039477d902a1df2728c6e109a51aae35586b70c6538f61ad836b05151fde2a183c707511e4e3fb87929c47059c2684e05807a38f263ccd7f07512f36025844707212cee0b0816505152ce60cc8d6481ff03fc2334b19867a3812589c6790df2176436a488781ba1dce152826e85c70054012812f05c6221c3b98267023203923b9c773010e324409c8b36921301c43b0c76110621d323b9c3f7025e12b44438449095613e464d87730ce221e2443c12f0ee60fdc043808912122c4c58c8135167212ac25684ed09f22cec64d815f110e21e25c7c08916670a0c13f816c910f02243278671050609fc153816d0566221a43cce2310f124260988bce91fb13b425547cd8f9a0fba45cc7b30fa122ce01e88af811e10543af87a50fad0b8e1fb812f010e2ccc25684ab115e1dcc00a8025011213b427c8c9b05c62e3c63c8bcd02be1124711884f10f205dc33882a701c90b8e3b98087011204dc5898b3b056e057c45982e3117231dc48448b3916623f463bc33b05712cce63b813b02722cca63bcb39026e31da440c33706dd1dce3b98c9b10fa39540bf81791ca2212c427835f06aa048442e8d7d0582220431386f70ce221e272ac87d0ee6326c388886c915f04c40998b32910f22bc4434e53811e1d64039875190421d42423c15f109d1dce1b2880d010e21f442e8e51108e05c43b982d5040e21523b9c84f06ca39441fb8089171e1dcc0af887918f21c9c269484790da21f41fb84ab1096122c16b8c768ee718dc1b2880d10ba19ec37a80870242212c0bd884701e20a7c3328825105a20dc3fe88350ee6043405e815909060adc3504e51901a21740bf817910963896090884e907b389441e4e4f83ee325a703ce0704c539361598da2907f20fc41e4e4b88ea057c0934e498166049a3d9c8330f65391e0938e459b121d5271ece3d0119390e2c584569c83040c71fc42508d138f61c18e3b8ebe1e943dc4e39802a00940c6830501c938de3df88210ec91eb63d687af1075218643088790e06220271ac1a30aa138b61998e2c9c6714743194e319c2a098a717c2b11c0138b60cf8251045d38ae0cf82389b3b0d042f247db8c76360c3338e250fb51e0e0dc827d1b3a1e0a3cdc65704e11d2e3a5879a9c5320dc3ec410f8e92043a457c0c5115d389e18282a10cae09ba3cec27d0cce1e74712c83f1045388e43e870f10c11e2640d87889c431a2c1604e1f8f56209e41488269c3b194c36547498e9220b270dc67f0d9138663c4881b1055385e150826e9c2b1e5c4124e1382722f6a708c6570d95383e3a587ac901b0cc415c47e18fc2206c4064e0d8c9a3824140866e8ee320dc3b84e0b8f2e1dc2704c5010aa1381e3d48797906e1e5a702c68b0ddd1e1e4148786900f20fc4034e03821a09f46ce876e9c03192c3374819903620626ffc65b04e137f6111828a8e931d243b94dfb87622b026fcc68b0c6537de6428695190135f63458d7c9beb201c41f87828edb20fc3ed42358cfe1bb2119c233050a08d2368c8150ed91b3636886270d9937ce34282be9be303ec6f7c42508cd37b63268dd09bd718b42964de9834e14242a745358c4e18bc228452f8a5e18a429a4d9787de024c6cb87c29bcf193c3394de584fe0a140ea4de3829a012404b4de18e52377e19b86ee9bbb05146edc087008e025a1acc36906b20a2a409c8130f6b20843da4dd9850a0dba6ebc2ad0ce93756024839287530ddc1d44099810e012404c4457856219d2227c44f0c56115a6e9c6270c5e11320ebc1a30aa5074e0e9828103ad374615886729b9f0acc33a4dcd856619ca6e5c089015537260d58dc78a02153a6e2c64d0cd9370e233862f0ddd370604480a9015601fc03e8103067e0abc6bf4da78776369a6dfc08701311e2e418878a9b7b0dc42888039070936ee2498db98eb636de40a87ec8f1f015420480a08e8b1d143c74db58b4a0fea6d9c3850e871d0c3da4db188fa18ca6d7c5a50b951e36419878c9b5b01546d5c219014536166c2878c9b531a6c2df4da780a601ca6d2c59f042e07926d1c64b0ce136860e5807e9b3f0abc0e847438e861d6404747bb90621eea3cac27d0f2a367641f879c9b370ed468c4d998f16365e41887549b2b14446aa4d9380aa028a6c8c03d011d36061a1867f1b010f9e1f381e49b1f1d546c6c8310ec1362e08a828a9b1320c43bb4d878ef2361641987628ff71ff43fd4d83884611726c0c4c90e421bba6bfc1a3051535f619e82c09af70cf434582bc9af30abc07d8469023e017403c83a89aef0c8c1a74d758bc235ce0d585549ae315642b68a4e9adf068c2a74d6d8ab213fc28b4d6b81f6119a6b4c1c903860a2a6b3c28f058a0d2a6b2c4ff0a75) (q (ReplayFast.packedGroup 6 0x363c04644498d7e11242564f579eae18ca7cdc1f70fb13e6602880709f2f3dec0464f958a4a37527c9c041012d3e462a185909f1f080c04d4f8d9c763b727c5c08d0da21d6a1d5c54707553d663288f588ffb057c3fe4f898a4a2c4a7c3c2a903a13a86206815f014920763428ea08dd31ba440e4f8582ce397a7c1c0ab1676397a7c0c4f909553dfe151826c9efb023c7bdce3b07093de63ab808e9eef16a47bac5a70c653dce07280e70cba09b27b8c65b04e53dbe05981311c953db61ce82130a6e17927b5c1ef0b3e39643af87cc9ed334e431985a907f53d9e2cf87c49ecb143c1c24f6386ea0fea7b0c54f1ebf18c42334f5d8b4a39c27a4c40d1e913d6e31985410a193d6615386709eaf02e421840ef873a38dc6c940e981de005c0744f559cb23ac472a45c18a4214a41c48d39095a17041fd4f539b6608a4055816502c22cec6b4836704b53d4640487cb0a2d3d3e2e48ead8d7e1ab469c8ead0c653d3619c8e7e9d2f3d3474b4e49826239227a6ceb11cb13d2e09f84391c093d260af80a09e8f1d543f9cd8d1e6d12fe3f984be9e8b363c6c94f17906a01ea6ccc6b90b9120c63ae87550e8a36344184c799b323692374c5a500ba01141e48f17072201fc1d3811d022a37c463c86e9044e179a40ec05d06ee01141e48f1716260e4403f81170a4214940e0854f10393d0e21c83829e83080c04c4f3f8d26172279ec75501253cee39d87390cfe1bca79cc33d0d161bca719c5231c65189628b88030c493cde10a8d9287cf0f9c6bc4f35881e08746bc4f33967602a4056805f044a0a2a798c0a900be0a2a797c69309293bd62078ef49e5b1df41f74f2b8a1e172a794c37100a60ed43a387b907053b360db83c100e63b341c14f2783b604aa6c5c11d1b153c9623181049e471d7c0464f218f761ec240ec81d07550af619c82bc9d6b3ad43de4f1f8caa1b2a78ec7bb0e993c6e29285ca9e3310a405d4f1787923c5602e807c9de739443708ef2899f1b842674f13816604d40934f11851603f408080309e1f36340504f0d8efa1d9c0504f0b8a860e92784c7b108e61cfa783c6590a593c163a387cc9e073b341c24f0181da039c77fc65b1dfb0a941364efb802602a277cc1e50f221f3277bc049012d3bd60288daa9de70fd42f14ef186da062a400c80110113bbe2b5856d00e53bb61d7807e9dd7072c12d4ee988e21f32773c47302513b9622186329dc70db412d4ee1827e00ec0494edf80960e5276ec439070d3b6e238873e9db33624239812b001a1cfa76bc4731d153b5629c839c9d870d5c7614ed3806a0232752c1171d493b46025844707293b3e1148dca9d270f1c5e64e718a861792723c4750ff938e602880a09c1b07ec72c4dc1822239c22a2c5450b1d36ce11480ac9af301440514d678a8a06ba683c15f1c96001c05048378a860ea241ac1c1038e0a2a419c063015120c6051800903c91e0e01a87829043015c6e0481f828e38e240ec4251af1206e01e8db28ffb00ec72347d986e23a4a1c1c37107050e1e1b8838687030dc41c0438586e20e121ccc37307310e7e1b9839e873b0dcc1ce439b86e60e6a3d7c31f1acd1e9668383fd0fb11dd63d787748e8f1e943a347918f4a1e423c0c7a50f011da63d287688f8b20cc3e24011906600423f1c7fd0fc5200e40d8802900320dc40e47f1906e20d23e5c83710011d0641087408f7f20843df473f90621cfa39ec8310e791f2641887f08c4b207c31243ef8f920fba3e3c7c707dd1f163e283ee8f871f2c1f7473f8f860fba008c73f00211d1e3a380108e831d04008473d8e7a00426c9c4091b252c4e0228392885b0cb458940ff885a03fa2bcc5791c1936f61e08dbc875b0ddc1d643a586ee0e92057c089015d10c61bc84308137021c04d4095810e02521d5c37707550e9e1bb83a68a1b0dec286438f86ea0e3a1cac37507290e4e1ba8392815302240544097810e025a5e6c375179937b62c38dec9bab0dd46ea4815886612a23fac8150fe9391e09880b31c8e024a766c7b30e9d3b2e2a086329a7311ec69c4ec984420a2a763c51f0a4e18ca711c47709da388a762c2290bc93ade08b8eb69d870d9c75d4ec180aa0dcc3a787630f7a01c403980a101460e6c079832b032e1e0a75fc74f0ec601c4050810702b6061275dc0591d753af61ab822704b53aee02d828a9d6f3adc0734e5b810e396a3c1ce5500e20a6c3c14eb988ee13b42684eb7803e01ea6facdf5037139ee043814d1cf51d4e3d287529bc7021c6f14eb58eae0232042c1cb0107020c009808489eb13d420e422b80a63952055c08900c208ac0554d3988f218ca683cd07080a101c69c4eb39ae6163a3cfc1cd051509f613e87af0f3d1de6419877887230dd41c84eb18e9e1d5e41987569d5f0abc1454ead86f20fea74bc0351d2d32be6568695195d3aae489891d0e0224623f6c7ed102a1eda5afc13702762d7a754c6890ddd3a9e02b8ea5808601ea751c6e3045a179a750c33b05793a7e1048dbe9053097c075480b9052202a74ec12b001607a274dc7370d9e192c39c4e99884a18ca74bc1b71b4d207640e86249d2b084c0ad80ac9d2700f42888db29d231fa43e84e8f86861bba746c10308d11dae410876a9d1702cc09547f9904e1fe23bbc77710621ec23efc8290fbd3a260cf82309a1b39943708d0c91fb) (ReplayFast.packedGroup 6 0x1fa864c0551be93b6615b859f1db13a467488492a18f0fcc0184f1d8452403a787cf0f00e1395e08384d90315369e0208dbe8eff014c1dd8da71e3a37d2176c69905d90fae1b08e5687d30fa400683eb21860adc3bf874503d143160a581ff0129430e15b813b02554306151826aa17f052c04a50bd842a028a85dc173106509f6193827ca1730a94070811e873710241cd50b783de023a816c5a5200a3aa41fd4f6d80aa36343dd8f6d01451f0e2ce81f5056e0fbc3e1877d0e8a04ac005902c8137081404d4e959b121e2c0948e9503c542d601c83bf0705418e01e838290030f141c7459b89fe14442cd88011ac90e6e3dd8d8d00aa0e6c050845920c542ce029839ca16307ec04750af9a72129a40ac12f1029123e1c187ed091d42b608184669e470f141c847ef89263c8c3f750aba0ba024a854c65508a1429e0b38832a14b1aec2e84fdf88ee13ac7ef500b8526402a6c1c0f51b05428e14a86648757019c1d54f9f80ca3e7a850cd070ea9427e1df805108061d543ac8d8d0ea2028c050807321064276078832b032e0a6c701509b80920e523ebc7d700e110f6211843ca1331f5420a509786ee0fea3cec57103661e7284ac063074d424e07d8468a1230efc20a508f858e268a846c4090735422e2018414a113057c71c4a67827a023252bc14d0135293e31d86649403127c32a86c693ff13241a186f085cb0b7c17282d314f527f64ff8a4913fa0b145004a4993fe0b241678a56948f293c524855f148d296e0288f0f00e52956532856914cd27fe4ff8a5505b6296a52ec14f063129668448a6114b20b1452e5089a112296c1688a56a1130b2c16e8a54a10b42146829087877e333a842c3b50772335a3eec4b70fb93c0e01c8f03210541f6070907ca1070efc01c8070999b100c0514ae988062426028890901452b9e5738ccd15d1341e6c48d8d081a341a840c51d1a713e5e01e8f96a0ff15241d6507d8cba09c2604c1fd181141ee60b81f9184941e607e8030a0ef1ad432c84aea0eb014404f40a780aa10240534ccd87820eec6664ae7877a0edc1e18ae6a0cf00fc1c14a45a0ce29127ddc63d1f752a8e4138816949f15d42b18aa28aef15842b98577149d1d0e01e8743070541ce0288072a0e301941d44ecd80723b3240dc371103541be837907107762bea838cd0520df0edc1e18af0a0db36346c9506b9b0e392a834c57b1c11419e2b985770ad62932522ca450ada15d45504a45949215a452250658eaa023a831c15b09a1418609c8473024d417e09f902b20bb36e4248505b8f663d0a82cc47107fe1f1282bc7590eae1ed43e88383082a10cc26c84aea0ab01541ce5053847a3962828c10101ee01f26cfc07d00fe067c6cf504f80823eca826c157209707fc04d5049855e0752823c36104b10e6e02a839aa08b362c78b40d39dae034c1688494a0871a6c24a4f1388e63c4a820c7ed092940fe1e68418a07b1e043f7503b856e1f343c881e6a07304641b3818ca06f0e0c81ac7ed092140ce08b804306ae0d841b38f731d7602dc78b50318442362a11ec03500a235e40508e5500e20cac078823d032e1e0a817c26701c940b62ce81e8a05700ec09f808ca053014c1cd50278272409601e808ca047189c338502187620ed457d4de18356153a341c67f098a37820d2c031034a0a2a340c6810d060fea80fc32d0da940762ad8d64845b08b480dc165015940661e7805d106d405e1d88414a02b053425450138e721cdc3258dd0a02318f4333500f80c6372a806c6790da9221e1878886a017032408650098b4a1732803c67f0ddd39e62388e789fab057c23a8fd501412ce63ac87570f6a2ce41c2500588ee0fea7e2c3731f89400e2188f748fbf185440b880b0fbe188e29d862308b906460c8818f0a2d2ce6029874f0f7a01c4039839d05362ce23c2c5a50b91145e0dc87850a2d400624283829fff0fd42e54ffd9ada1e163e587849ff7198c70f834a9ff313ac2674ff7825e124a7fac44b1dc91f5e3eb84149fe705347c74f0f9e1e1d327bac5d10b961a047ba4ff18a4a3b427f7c5251b5d3fb60b380a89fd71ae427c84ab1fd30fd42e44fe78c6216ba7f2c5a90b4e111421f86329fc7363c79a4fe186da09727e2cdf50b323f123ebc7530fad20a61fe8fe0816302c44144fdf8d72129a7bcc3fd006a3de4029874f0f7a3f7a7f0c053011a1d543ac87bb0ea23f7e1ce856304553f7623987c49fb700ec0474fd98a020ea27ebc5a50bcd3f563b487cc9fa7196c1364f2d9e5a04aa1f0c3e11ba93f4634985ce9f9f06c412b4f67880e3d9a7e6c75300e505ae0b580a89f9714043194fbd9f7a049a7e4c47f08fa3ec27e3c59d0e7d3f163df87c69f8716743e24f8987aa3e227e0c6e10bc53efe2ce81e4904301741d48821074d3ef600581e49b57103c6d54fbb852a198a7dcc21d1b253ede25584a90caa1a043194f43807e3d0a7dac7f10d3d3ece1018dbe9f63148429486329f5f36dc1f744bf8ef212fa7d6c1a70a12064a08dc0571d9220d408d8ea69f57040c235479f838a1e7a7d4c4751f4f102c39f4ec981523b246e54fa59ef6024a7d1c4411eed3b2619f8ec89dab084c6e54e298e9e1d5c769439f873a0e7c202845c9beb101c76a4b39833237d459c47dd8846117421e8e290fb93e861bb8db49f3f019c1454f9d8142))) (q (ReplayFast.packedGroup 6 0x2086362914d22c1046e03b900f044a3f5408d4077a01e08944198057038e208403b83a9074e040c6bf4821838e072c8078225044220cc1bb8e4b00ae208489f83ad1bd241e28b1c3d900fd45861008f8aa2bf2c242fc8b0aa2bb17241fa84a6a2b707cc570515988ea1cfa8abcd2f07822bea7d3c4710b3e3e9a8aac0531be9454e249849707ca0dfc20a515188022fda8a7c01f015145361fa84aaa2970fd42e751499f4612b28a3c41b0b1236ba8a2c1ab1b46163a8a1c1670159450616083149e63189c31685309d8b2cec7984101845216947628ecf0bce095c12c80ad02020d0c1548d7ea27f040c145513d8a863b1289dc25704b20aa40ea51398d8a053c47e513787660e1283cc057011220d403b9078a26b194c298513386ba0972861c3d708353f560898ea69ef343e43e74f29870a22e488342ef83e60bba76cc13b1db13c962068fd49e0b00e47944a4984923c12172c2e514913c0e1df8f028ffb11d43fe4829806a20a26d0c3d71b41385614a8e149c5311cc8614c098e1638a21f4c00f07d1299e01f8a66948f07ec60445778aee291a1ddc3bb1ef101960328f249e970dc47a54edd807e3b7286fc55921bd415620490548daf0ca436b5011852a404276bc1351dad038e18180e296a30c145a849e780920e42443c657110d271e4f289c70e1e279a898c36104b937d61d98df4a25f0f2c20d512d9c9a1652895c3cd083544a602e8e74a24f1bbc2f34d9d9b3a178a42ec3d7010a072c42e841ea24b0f347434d6f8a0215f46b7512389da12a27c6c03d1f1a40aa40ad063102a4092890c3711c092c4e1e48b12a23f0f4c589511d88f63ec288dc053210544661fe83b9216543461028dbe9ceb010c73a4dad80aa10248688daca22f38ec7705115856619c2889c04507aa3682888c5b30e7d443e1098d789d7f014475f510d81aa00c2885c49b07f544266b4825ca20f0ffc26d8414a20b10cc3a1510383f61f62880c3fb1cfb0de473e4fcd878206dc7e68dbc9fa3124c2cb8fd0a1ff0f1420d50fd8c9e19b287dc2f70e993f3e1098fce932b083c4ca50f986e611c4202873ea1ef17942f483430b5a132626486ee9f8b0eec7e250f587a214941c950f388e2125284cc49107fe36dc84c50f1808a0f241c850ef8f621ee46c687530146090403950ed9e860432875c40d0141011e02380949f9b3f343dc50e9884a119220cc0571cbe01141e9841902ee01f2873c4711f4d43961dd8df49e9b0f4c20d4e4b80ae3b3a70bc0b31c950bf617e8f4c9c2b385c70a8fba9e5b0adc2cf8f2c8d4319ec35050e38c7e19ec2dc869ea1c3191c1314d83896e360a3b9c65d01c21dca86fc19b0bae359286ec3f702ea134a86cc29d0cc5435e413829f149d428e081816c9ff703cc0864f6d9072209c3324f05852e15d431e87191ff538a631b85750cc5389632182629c2f18f41304b5185422cfe32b826c96671cb41568da2962b18f485148618c9619b242ec18104b91bc61a086f090ab0c5c19c82c08f1720fc36a41e78f1636240f381e307da002c09540cd810e0334595484f83ee316235ec6bd09551b5e33e86d6908f43641a74845806a01447148072903f0a8c6ff480d8a1e3e5a3d1c6510f450f9e3aa8d8d0eba1d141f347a3854e19ca3b5c2a70ca209b217bc4091ed90bbe09b82b701260bbc3d1875a84bf1bbc2f140cd819a212c12f885506160bdc15b885d05720afc13f862704d90bde066884b04be21541858c1e85c7084c12d425f819a212c1fc81eb03ee07cc60f8c59061e1732071c65d01c6385a066c25f0ed6197409780cd01120b8c0c68183093e13b427c8b330ce221e462e42e385c604bc06683f7002a009415082f70956207c7b942f785ee05e442342f785e22032171c76b0cba03344228e271c2e0c041b082f705c521160978089031a060c24f84ed09f22ccc338813110f22fe23b5c12f019a0fdc00a802501ce12b432b8e27025e0fdc25684a9004a00540738089030613b427c8d81166619c4098886117f1033642280cd01ba212c09c8c5307ee033406e80e1095202240bb84ed0ed6213a423ce2510b921160438b2a8ed72e0c0af8c5484bf04e462940d186720ae2066c0d104be03340bb884b21ae1f1a066c0cd01a2097c3b5884b0f8f04c409c8bee8ed70fdc27b84ab1c4e062217bc1ef10a9076e0ed81df1e09097e0438b1f019a097c097813516a613dc86b425f90960346066817d083903361528087019a03441378b3f0c4e0adc15f885c81a3021c0668b1f04be041c58a83f701a204bc09a8b5305ee23f42558b5502ee211a17bc087019a2c7c068813516a62d4436286bd16b218145ae40d184be041c58a8087019a2d442018b1f05ee034432b888710950bde185884a81a3021c059810704be009c00a801d004a2154422884b10fa053c0be82f716a621b442e8473090e077c3e3876b01a13e2e36285cc819b097c08380cd17852c56043808916ea2c54066c03b016604c47c580cca1b707dc049507d854a41f286cce1f0cc9435e1fb82a520fa12a2849c37706f2424a436c87110da00c286ac71f1b45434e15687271101434671b8df49c97057c7258d87014d42fe02090be8d871b0c3195089881a422274ac473056e430c0058e9485db0d2417650cf89e21062866c1671cb9262e2ad898a84d70a9413550cb80ba) (q (ReplayFast.packedGroup 6 0x12ce053916922520df42598229201e357e1ef841a896745a4894803d03ee17b42ff8e731db6357c34a84b2a2d3181405391b91c9645a28dcc1f70c0a44a405391e50452403c8dc51e58c0a45a62f68c4e8fb30ebc1de83bf0fb22c1408ed169023a45ba8f1cf5318b547867ac80e8a2cf029c7c2916703963a9c8f091e31a660ec468b51e3807a0dc42cc91e31f522faa8f1c03d06e20ec47d48be6a3c334b41d88d10a04340841be91dfa10a2bc28d3c3d71cbe02140bb841ea253029c7a985ed18b52fe67be83af1aaa0ecc5fc91291a313df66aa83c116153c3e6cd8b0a9c773b8471d8edc9e133c2478783b315e13c3e5828f0987820ed46894edb8a2231aa6e1c5431e1641c42f18d9d1b85029e7be80a7075e107c27884f703ee167401e808f06e21d546298b831db6315272ac40d0e7d12561f78db70929318631786c697573c247a1416d86c213dc0c48319067605b259ccf9f08c60eb20b6c4f71756062447e816c939f01447cc8e55020e06c48d38182932b014478740a7814e07dc40d82e38a22315a11ec74f0ec608f2053c1f71706029c7be8c5d0476265459c8e73139e0d8462d840f158e39643ab82e2939f16c436685ed139d2ce64ca81cb07ae107c04184f7022e17b45e58fd518c126568ef8dfd047626540a38b390f721d7c72c8ac69673174c2ab803d070a0e0c2878433158e39646208b39020e30ec07483cb0a863d642c649958ba6155c11d85b101162b1c72c8b3918760f2c4ca51df9ce62f0c8eecfd518a537f60e583d7083e020c08a811d030237f47754f9187963e424e7ccc10aae1a5c5848e59139e2ce41e58d16967300f459c51db88ee0e6a8dbc1491d6d3df60538c450c0a3172778c361041d2ce62048b38988339647588f9895ff143c7be45e98a8e163a053c0a70bd2315c1de83af23a631123eccaff090b34bc1d98d04814f12142f491b70fb207dc1b684fb23a60f3401e8c410a220e143d887b91b1a1d7c049812f031a062408b807902b6096c10984f5014e30f47ea8bbe9883474c1e684fb06da00f4778807904b6084c04787551b1a364c6204ef186da00f40c68ef1025e056c04987551b1a1e3c62051b78bd207dc8db91cd8c02315a04fd1cd03d6097412c81b10426027a7f1cfe31cb1087e20780510eaa1d646c687510142028c10f807097572eac0c651a7a34e095204fc051108a3954097874d0312363404f4dfd9d7a37f25d5c0f703111f660fb85e90fb22eaa8e7c7cf0fa636343a8823c8bd312142f491cea3b334ac21c8beaa39f31141eb91d28bd30db424281cb04ba07ac7758213007a473c5c145938a86164c83885e91ad112162428ac6a3af103c8eac21d106320c404751d389f6107a76dc40d1db5473e2019111811e1d743aa87451b1a44428d4c3d7083d44468d480a2a197164429b90549ca3056c0c445bf879e432a259c59d0b7d121673b91d3239e39dc5c181f700a20dc472c881b0e861d543ab87d1188a17bc8458e51096612146304e5188064442259cd8d0806422c05085b302b61cfc23784850966394469f51cf83ee39dc8e791d3877e31122c9c543106e164c83880670cd60a2c2f4c2270dc617a28e8c5950b26140429951cf97060db427c91cd807a023c3aa8d8d0eb21d440288071020e01cc0d8818b04b6469e0ad821320e91e0e0ad8186843f03c4195821f0f053cf68d3873883cf0adc09b81e71e79472e3ab87b310290b8e028874f0ec639546bc81b105c5027e0ad809ea39306a40d24e8f86ee425c2f3900508f63a3a8e3c03d094e12ac219812f22d94716098808ca38716241f14fa982623ea479e4ef382ce3bca8e0c2b703cd46fe2f78c5aa37b46d43d85137807a144489b5043887211c482142f585ea39fa8ddc3b5045503060608070a3732bbc8dbd1b3103546d62029158a367144462551b18356154a8d7c83d0da946b60a784ae8ee30adc09b8128887b04343b8843ca3570a8414551a980123efa741c4ed08ee3a0a8d3c5e10b1d40f68d1903d1e251fb67a187ed23454696054801f01ca0a840c151a388e610e409a8490a30f11a426b5165a30e325a876c0ab045a0a84762479f8f3e45923f2c7e50eea43b28d0c7230469467e3b9826f0cae12ba8cec19f03a1466e199836e90272cfc07445bf870a204c2df50e78b32439a8ccc599080e1cfa8cbc599080e1f1274ac13b1d29465634682be898311d426051938a960eb28c8ce29197d463e3048c58a31b1b9c34840c181821cf27a8c4ff1ea214ea8c5d17d188946263c68fbea30f17f46ab51858086044c05b80e6a30716748ac518181ee0a2a8bfc113016e04128becc591a13182460847c388e604ec3e14ca78c0217bc6534aff8762344a577caff07660f045774aff9a120ed457f513d8b4a44f28bdc05700c60f7a8bccd730796153a6dcc03d02722be46dc809282d7017c0b54af988e604e42494af595f2137c57a4ae583e62b928bbc37707ba219a8bac361063945ce1fa85cc9e673ccc8b8c28900c23b228b7c063106605847644cc7826e04e46635035887240d47a1516d812638ec1c1516b83e6309a0b2c22502ca02ba8b4c07701051dde7a187771e25357620083ff1ab9459e8078225044201dc1e791659b16020a8a6c36106da330a89fc36703920972753c1171d4d445e10090798d8a17427ead1171e85) (ReplayFast.packedGroup 6 0x273e10085d10d823dd245cc4770292448a450c14706c20632432c6991cf121762a185e5049a163a159c1491fd6217408c8e4d1fd20aca42ec0e90ed63d64410c201214920361fa84ac8bb710045da435d807a023c3ac87b5070a1d5c3e887550f7636343a184b321150d4e2cf89e88657010c8db416d9cb200f484f412381e20cac701406983e601a204fc12f101901a604f8069024607ac42e8c22824701a41a9809f197a06c40f5803d1702451c742912f172605b48b58abf00a201cc3a68cb11b1a1eec82a8d930bb600f41b88051108a01cc52d874f02461f121a9c069013e07ac053803d06e20ce45718b9719963a1412b8e731992084c662840d08e235e411e8763070a1f1428785970b950ce60f5825d06da0d5c12b8213227e00f45c0912f1d0a2dec070850f070a1ec46c6816d1af22b7a0b6c409081a32d2070cdaf0ba2451411c4069813e01a40708c4d0382051c0f5811706c2060c0c689cf04b20cfc11c841b0b4a36bc80483cd1c1236042f140e1808607ac0e58da104ba0d4c1ae8eba80d3051c04f80e100d207ac626837d06c209640cf8de503aa0abc133818d01d245d427b8655089a18c411c85311b5d038604f89cf00d3051c0b681eb189a070c1b0914704b244bc11c8287067e0ce4034818303120c6418980df09e21abc36080d501c211ac73e88210a3a16240c98865006105b60b680a7114231340d88845159d228673980a70272317a0b6c147189a05b40538b8903d6070c1b0912f228e096411c8287067e0ce4034818303120c6418980df09e21abc36080e101aa11ac73e88210a3a16240c988a1006120867ff900282db029c5c48c6b03d61b140b647e18bf2330a052c03d1042445a04fcb87013e22e40528c22896712cc3f040a59896100c0f58147022e0d840c1818d02b6136484587cf1b1a02941098258917307ac0e58c39196e100c021803d022e095c03d8213009e028c3b187570f6602341c1812f08663ada410c8210a1e13641c288b9211531360f59130970f027c5c3804303d6072c08b807b1d86097261cc1eb039644c211ec7b10f7236343a98c38813f027c65b8b7b17022afc20180bd007a014411e83851e061ec43dc8d8d0ea635e4050909d20e508f6201803d189a04bc0468757047931366268403184208f43ab9026989b143c612c1eb1fd636bc66185f922d52e060538c24813f027c62b47839f32100c84580a1020e13643c149cf814e31a22e7c6c50b9d027e04f89cf170130e68398fcf1af1273e0f5836104b2084c01e8147070a1ee43a987b11b1a273c3da87d3158a100c84580a509b239425c2c05120e6100c7e780a2970336547cb81eb18d6051c83c91610d8a148c1fa9148813f07ac2878b81013e30e42e890790d261aec0a38361170930e6053803d189a100c04687571b65027e5c0850f03d6360c83c8361227e097412c81b1013e04e4564409f842600f4028809f00e613643a687511b1a1f4c6bc8d932116103c2068c39189e31242a1822716721f625c0c50f03d6029c7038d9520f22e02703c50f03d6365483c8c6a9b6708f45674d95814e2e225c2c03d011a1d5c3e88b8515a62b1456484e121152e1601e808d0eae1f443ad8db70eb21d443aa8d8d108a3e646ca81b1020e056c12a8187042613646bc908b07ca124c6234b81807a02343ab87d10eb636dc28781eb1712174434986bb17022e145c684e122a53656028907500e6084c0d882549b07029c62c4c6b82722e123f0d055211a1e3c6c9819b1aca1f846c14bf985161f6412d8af7866e179a566c20f04ad2a3e3b5858e8fb3088c3ec4a819c96316a53ccbf720322f9a4f4c03d23ad0d8e1b1825c8fb3089c14544b39b26175c82a42b39b4619c432784ac823b3cd45fb40a7814e047473682b2890b0ef41d883bf15ed0ace053811d201e0acc1d784b3090a474c7874485814e047480790210565047615983af096627a408e91d31d0e36540fb8bf91c76351a08ec0a713d20acc1d78a79023a1f642424a7993d20acc1d784b314f2474c7be4a7993d2029c15987d922ad27a60538229056627a48d381f722cd27a605382b314f227a41d791d30392088459d8833204129e6053822504420acc1d785b106fa27a48e99021214e20cc84a816108ce18ac8e8866b1d8927a615984b313d244bc78749e995a60efc62842b3814e27a473680a704423b6c4f4805702ca392c0fb82b314f22a02159d1eb05652a060fb8edb014e27a472591e7189d29e605381f713d2392c76d841123ce180463549e9814e0df48f28229201e3b6c6af8edb014e4794767804f0452450c80789e91dc607dc0d8803d06e2167453c91b3187231248de838494f300f47298601159927a605384b323ca07dc76d8229201e0df41ee80ab1b6608ec2d8803d0a5e36541c28a790f721d7c04991ed04b62a3c0ea82af05460ac4190828d13d22a04550834f0c7a031416d8e069db7029c7a991e48567029c259803d1db60e143dc875f012604bc638836d09f606240c681671e760acc7625159a2b21d528f2d1e518b547b61b38b3a9ba33cec8098dd10c4e1bca8f5c5eb18ad47a624083faa3cf206c2f791b2a3cb12cc89491b99cee31728b4d13f1d8944a62f78c449e130db412c44b3814e44a425991690452392c8078f088967029c2598e4b22d344a42f685ff18d5)))) (q (q (ReplayFast.packedGroup 6 0xf6212ac5f50c1631c20f4c1e9038e015c054816104a907a60418e6d00ae07a21e7c5f517950d162b68c5686731ac4361425580ae3b2211ec6290b5d070e0fb81c283d3059481841d9875e106a0d2c4410172039a0c8c7630eca1ecc3a8816d9dde0e12094c659089a18c42984125824a04a400583ed03d1047621c8d4282170a8c3cd40e1898213a43aa87b11029033e140811e81873d0c3db8db70da210e43bb80b32346056c72b80ce809f013c62b40c180ba0f341d3409f870a143c2e84085829e0d8410086c5063a445c40f9130809f027c8618b83013e360c027808501823d2c62940c195c62b7c06140859b06027c5c180e10182311401e808f0eb21ed41c2850f0eae1f443a1843306ba422c26c915d0d7202141e78c3a81832b8c0e5803d03d6030428783850f721d7c5338c1e81c3013c5e140c397820d741a98a78818344fc2e8825704ba1ae41ab80e0817f0ff480b4085839644b404240a5834a06a4145409f9706030404f80a51e962c02052c0a7047604c405f409f9706027c02780a5009e2adc0f580c11706027c027803d0186143c1c28f970f721d4c83981b1226200f43dc875320e606c40f58339225e08f40a1840917d1030e0f58d83009e2b7c6d7803d06e244c474281b1178e41cc5e28bcb1f4e1d32060ce73013d029655d803d011e1d643da83850a1e1d443aa8d8d188241cc1a281b1014a3e445f340a59b1a047204fc0c115f6030c060803d013e023c3ac87b5070a1d0c02780a706e208ec0528bea81872e8c060c09f014e08ec5c18ac7007a023c3ac87b5070a1d0c1b880a502d902c635c84f922b90296322808f0eb21d440608754813f027c195809f009e360c05281eb04aa3d2c623409f814a013c6c18625013e3d2c058915b1e96029c11d80bf027a308205fc03d06e2042a058c1eb1b0602c405f8f970a1e17446d786b915ca17e440940bf827a2afa058c0a7007a0dc411d810b00a2100c01e8371025e04f4058850f070a3c0c3d880bf1b1a1cf40ec8d78816330946c1409f814a013c6c18625013e3d2c1b08b0103d600f41b8805115e204bc0588383018e030c7cc819115d118967a58625174a0cac0f582548c4b18947a5877103e62e523b8c1eb0ee23e5c28785d11b5e1ae40f987e117311dc609e8b7a8c4b3d2c0f58ba704ab0d843629117029e40242919175103e09c412a8239850208e2052c7711b06013c3c1409fa22e027c05245a38b461892578c403108a3b4c0d8875504aa363488747838f062bc45f5803d17b22aec5f78143213e3b4a578c78317d60d8401e840315762fbc84f91cf011a422c097848901620e0a3c1c78315bf07cc5ec48b98ba245cc04f84aa902707cc6614783829e02945e04771809e2dd2195c1f3196d070e0f98cbe8183310402880c120e5042e7cb8e05011a1d643a887550c8a01444228f990183042c06041918e9e0764008410b82160642058c0510f621ee43da8d8d0ea61f4c3c14069818e0e0a027c03d00d2360c5c1804f03862bfc05880a722561d0c01e808f0eb21ed41c286450eaa1eec6c68d1320aa364c0cd83531ea10bbe02e83cd1ce902c619587711a5e1d0c219803d011e1d546c481170086100c4598d41090e32f440980b105dd21761b686e12025204e65e8e291a811dc608b88a11a5e136420188b2865744140a49117022e0cac07481c704da2cfc7f484488387013c5c18069017a070c742803d011e1d546c68b0500a23d246a441c39a5e05b4582404f8386430c0e18b8300d2072c021811700f6013c2df803d011e1d546c68ec31dd6084c6c980a3080634121f3c5d10b9636bc12e82570b4e2ccc75941c39b062e0c03481c307ce44bc01e808f0eaa2bc46c687bb1b26415410985370ee21f262d285e48ee33ee458444c189d2476a24dce4d166606321f3c1c3170601a405e912f007a310472c87551b1a1d643a88c3b068b00f48398409024508e613f82388387360c5c1806903860d1457d4123853601446bc80a1032e048a1a2c03d18821d0c72c87550eb21d443da83850a1e41cc14d81b10f76029c1a2837d07b6432c68243458c8a39643aa8d8d04763cd469985a51ce2084c0c883e68567192c36541c38386360c5c18069017a0d740b68345056600f404787590f6a0e1428785c90b4a126a159c345007a023c3ac87b5070a143c20188b315e20acc26085c50936150c42e85e30cd64352260cdaf093700f404787550806126c56f8ed91611126e24d821d161d126e01e81e715c10d1601e808f0eb21ed41c2850f080622cc41082b39616138458041c380d200f457f814900d2360c5c18b81007a0df457a8cb7170e1d643da838308660acc0e181c9172e09341298345170e1d546c483f508de172424d818902b61dc21a2c03d170232dc5c387590f6a0e0c21988b90eaa1f240a484a9095a13646f98813020e37040bb8c41068a2bf4369840d02be13025cbc1491ffe17442548df310262cfc0c089fc970f00f409b809285670524159858f0b2a0f6c2a083a1170e0fdc1fa8f4e970f112425686ad1ead2bd66c181491fd601a45c1803d011e100c1ae87590e8622cc82b87510866136435f88b909520fdc1fa8fff05662e1c0d8824d04a641cc0c48af51d1e457a5c3c37d0b1e16541ed85411a712e0610081550d8a45cc88284ac95c7072c4f4c2012261) (q (ReplayFast.packedGroup 6 0x17e41980a900be11aa7c0c63d1f763ed44124f7d86ee0dd41ef4f7588e629727b7c2b718353d9e225909a9bd7189c6f545058a0a064a7afc6310c5a1202285c02f032618c4316850b23d129062b18559148129362b18a4c8f5b1eb43314a4b8aea157c2b48a4a9eaf2a8c33145818b0238d20a8c5d502a1210e2e98d7282a31b5430b88191085011e0a880469e4300e47e644b3a2423e5c3ab84b30fa202fa091c12300e13ad601a8eb520a93c662d28f629e1f179c2f181ab0aa13c1e0258c4a9b0f170476847419ede361c84441dd8e8207741f74ba587ea0bda259c7550f7636345d284b2808f08140234f039a1604e48504dc79016205a3d6caa30c2d1a9638982cb06961eb487146a385462cfa30dc6a30c361a921a8c2a305150d362bd8dc684eb0d4413a834c94f70b9c16a8a7a9c6318f47188fba964f0d2c70f8fba94fb0b1c17082d914f9070e0e18b26810301141e4805d01013bd60db8c5684d30dd41344ca786e646d2577c609194d12162428aee9dd706ac8bc4829878620a2741c3731ecd27f62768eea8c9319244fe4771807a1dc20b4c1691d053b0602c917e98130a746044a9382062a4a2cdc4091d81144e289859a8b830dd42e04ef387ea3eda0b6c7510f6a05b2777c68707f51bc64ff86f101593bae23b90149dc712dc65d4ee180aa1b84077c5e70bc6084c29b80ee9db702ac1168ec49db30dcc8cc4ba58eaa1d643dd87b520aa15641c2435d87620d7228ec51d174936962a48da49d931ae48b98e569d870f1c2c94ebb8fee004c62547d787fa0ee43eb4eb79b3a08ba759c5e31b3a3aa274ec6310c521142747cdc521fa3b7a6ddc3cb082d2aa60fb91d49527131c6f740c3807e030a548ca9115261c4c5544a918df21c1c5484c89887204fc82e8ee0990b04fc6dd8ee09907320c67c8d010c1a3212641ce8f190617fc6444e8f8c0e180c67e4017802e007c03f4a47948e41ea745c439178539b621c89629cbf07ec62f4a9985c631620c5c333067e062a537cb4503ee33924e3c9c70dfe1c1c37c8a9894db31fc6488439179d299612882a9233515965368a650aca29ba724c15f1e26361c3c745df8bbe06ac2a74a9b96260f2402e8fd91535391601d8e491c8a471272bc6b91f01394e0a090429ca307ec10a91109c9710941d34e479fca3d8a709c05d075235bc03f4e0787a6433a702c01300ce371c1c9421f8eaa363477a821e9c071e443e64de98eae342a6d9c47d08fe0fd437090090b96178c3598fca9557081435d900895372c4c78390f0952f04e47694509834e14242a84a9580ee013a504c2ad0c9a1cc433849fd8526032413242e593fa0b945048a03058e2812504c2d9059a282207cc0f9152e2a543838aaa952f1c1438e8a9a81f31c6438b86ff152d03de07b80f901512c6e5a08135163534d66d98d4709b634d26d9c4dd09be34aa696cd4f1a5a138469f4da58b4e1432067c289019d03f607e80d91e3136568c487629a7718146614d2f9f622c4a686c4771a19349e6e5833f0151349635c90089a1704e40464ccb80a243aa4c2c64f0ce126064c2824313011e463c087911d39332603183a8824f1de40934cc5800a369265ec4031af132d636291ac98d714dc7794c6983de0d4a04dc14b013510ee21d8f50989b169480249bd80ee462a4d2c9ad134a0b144de4c4b8a4a0f1c1c94c478402411a61cc03d1f2e023c0979056984b14942e44c2380a242f24e2c37307fa3f0a4d1c9a313560b444e24beb83e60d4a540c3c715011f2611487c8942b28541688a08976b3dd435f85d0974b148c7b44ba3878635025ccc73b0e6e19ac372828a972f119c3178fe68a9f141c2a74b8788ce040c4194b818cb618ca5b3c52321012cee7a08c5e961f0adc7454afd854a467a57dc6b922b92bd6287915c95e311e488e4ae980a64392572cd3909d6129c39b843f0dba18ca540c525071d29e6100852520f1299e03b8ac694bb014c2038fc48f0736f4790915483730a740dc449782821a6c24b44bf8cae09ca20cc475097e392203bca810f0601dc20c8c2c8a5b37a40c98f5f0759140e28185af0c4e14b23c1cc450f0620562fa8c56902707dc59447e183fa306a3cdc1f318351e0e03b8057222630b23bbc20122651dc601d8bbc8d6305147c9407780ee010402b8da71f2639b472f824d02de01ea312c0b31e5913a61d883bd1a4d0fb61f68d3b0766342a1f6c3b1077a3492195cb4907662d5a134c37b07e6173489a85ca80ef01dc59541e9a09e2caa0b0c40107fe2d9a03bcd8300ee397c0b08057083a05e40f481eb04ba071c76441e99cda084c2748e5f1cda08841009131038e2cea08dc5f91ab101de6c181e906fa01dc08d83ed1d4d01de1be81e906560f648b7836700ee09a40f5825c86c707cc60f4269988a0df40f4832b07b2392c02b8f85106645bc1b38165201e08846c5815b00ee00f41b8862506c61ac48a88269031a04bc5fb8bf10126167c8ac4269840245bc1b38377011242ec27e86c514ba45d416082690c5e18b47b446b18d62391c6a646b1807a0dc42cf8fa918a91896312900e8657392c0e58ae30d6207ac8b5832b04ba17e40f9914c8e7b0db427c818c8d8704dc70946b19cda2b8c312c21309d300f40f38c1e898317e462e409f807a1ecc04f44418b8a1ab435f910086c708041b143ed8396) (ReplayFast.packedGroup 6 0x5ec0c087730a8a1a4c257876b06b60dbc37a82bb131625944b484870cc2209441687f10ff6139c4ae867b0d3a182464844e58ff213922a2c76b06b601d406e82bb054a0a140ba836f02f606043b9896b0e46259436b89cc86b7155c3d18eff02f620f206ec0dd0aae1e8c06e807506b6155c15281d086b703740bd85451dfe20f206ec2a501ba195c2ec835b02f615143b986d792c618ec4b445d98e5a19c22b7c5d9203d0d6e0c0835b02f615148d583350ade0aec4b286d712da25721adc54502f625a206ec773057615bc8d583350a8a05ec1528fd303021dac06e8a0d13de28b450c8a2b144212e44c586c281bb1dac0c0817b0a8a46ac19a856f05761dcc4ee835b1312255437d80dd1445277631c8645143527364ae86d712d225b6361896c86b706041ad4955946a255451286c314610d6e0bd8773095e15148d5835b2006351a361c7010d8526ee63a81f1197d262e31d8641146125d614e8a4e8df71c3437d8a3292ab28944f884b9146920f64b389690ae2255a36bc96512aa12e44b646c38cc220f436b4545830215122f4c0091df115162a2826a8abb04bc4f58d668a8b0aec2b791ab066a0d6c2a28f590ee61b0c86e84d5212615742f4897512fa1a04708497d824226e24bac48b12ea0b5c4db89778e1a351a4baccc30e1a04844db455d9eb226c44ed89df09a611fc70889dd05ae1572361c6c31bba1652361c6c3136204844bb46c38bd212e409089ba8bd325d44bc897d09121c046a3459596be32ea2a2c12f0ee60a9450944b7998632ec26f8cb683cf02a411741d583e6079a0d6cd351a59037637b8a2680eb0db403a40cf80ce464a03ac357019e03743b58b510bd216540ea898b0d8602740ba82a504da18ac13587731fa63b7c06a80df141e0ebc03a91ab0302045c25b90931fd235ac86e81ad1f52163a25bc4b709aa2da40278cf683ab0a94136862704d61dcc7e98edf0ed6165419b856f0dda07546b4854493171c2c4e646c38bd21654152826b0ee63f4c76f8b510ed6037450780cf075e01d4361835723551b0e0ba822103021b0c385898a8d872e840278b168bd31dac06e80cf12d115ce066803081bb037413540cf8ae604bc36185e90ae603342ca818106ae278c06f80d5022e3df415291ab019e472412b49e3825e2bf41d146c3812a037c13545e993f20a947e98a8f13c615ce09785950ee60a94129818106ae3f4c50786c31ce62bf42578ed10ae6045c59983db0bd246aa361c2a51fa601d42ca818106ae0db412980cd0746045c7ac86c3145204ec50f8b609453165403a8b43143f46ac2c781a70a8e0dd420e83da8d8704e42ca835702ea0e8c08b81eb054a041c09b83af05162b84110803518822e521d1c3a302621b0a1d1c3a31635284e59f84ae941f376c1354a0b854a2cfa4fdc40f0b322aa24fbcce50fc22ca22cacefd0cb619444fb859513f30d5c6b449f780ea315a4f6ccbf1a7632da4f1c56504ad27864f08caf197d278634c869719d9273651886ff1469262e51887171449248e24289ed19a20ee466c4921924215d42af89f6924327e42b18a2e8ae7045c1f1456f866e46aa2b2c333035646aa2b0c50f0ad2292a1d1c3a3026604ec59043a3827a1b0a0eac181022e06b620e83e280eb0334152826d0c5209ac06e8b510ed63f4c2ab82bb124246ac1ac83370aca01d41d181d5035a2a2c5148aad155e2ac4169855d8dee330a0d6c1ad13c107564918cc303aa15744c541d593c615c452886f714a501d6152826d0c5209ac3b58fd30aae075403a80790ad615bc2b08573155915be550855f153d15ae2ac856b13991596152826d0c521dac7e9826b0aae282c12981d500f2295403a85650ab215bc5384075854a075403a855106ee27ea505c26b054a09b4314876b1fa6155c50e83a38aa20ddc52283a313f73eb47e74921854a09ac06e80d501be2d443b58fd312423ea40d38a1c9313282c50787011425248e49182d505d627d42b88a0e9247248c16989fb0ae228c2491ca8d0aba28fa0d6c5671311069e0d381ac92430a1450f8d7f106a0dd41bb8557030210741ef906f124215644914a1f943a06ac1f985c9143d292e464856d127d287e6ed8acc85770a9419882bb04d928765258d71149a2ab24f9c48d0916249a0d6c1ad1f9d27b62428aec93d7123424589d0896f27ac25b8a1d0976289a25bc4b9096e287a4f5c9ed13d612d44f9501580c202a2110c061044202ba809c0d501be1dcc7e7886d10d2213465cc48919710aee31382baa007359c4b2848712c5359e4b589d5091227720d7c1af1ace152c8b14fe9874211a27f3c29d0fb53f662eb8f50819f0a941458835019e06840ce8fcf81be44327d4c1a11f513f366f083ac8fcb171436647d78d2a39e2070c47701c110d61fe8039076a014c05f87d70fa21f3c3e987b30f761d441c1902900e610d4079829b0fca11727e5cd9d200d3dee01c8f7b1cb13f162d280ab04521f2483480ad0bce36042e440ef80aa10240774eaf8cda371432585c881ef015c055807d00fe349c07b8eae9f6f0f1c6644fb588061ec43da8d8d0f761f4c3c7c78f211a12dc20a4381890e0e027d4c19d00613e9e31c85690cc50cb62ec86ff065a198c41e86d88d0f1a1c3754f9986e23e9a11bc19f046d36d60448db49f230f4420d40c3826a030a235c6b91849))) (q (ReplayFast.packedGroup 6 0xde419c40d3807e034a332c023003628ac01681171ee5043e079829f021e1992508ca15058a0b745084a55877e3ca2529c0511d99294623884dd091d293e3058c9a949b04c409c8be09497283470485e28fdf11c409f87ee947f410476e4a3da3b2335a51aca3514d61bfc5344a39990e08545cf4a37998607e464d4a358e0a1c5c53a4a33850a15446ce40fb81f63fa2518c03708720f0481b4799878e3c2a157c2af0f3128be33f864b0e3e1b2250cc0c9143128b634286ce945709fc1408283208928a6475870f11d1289e1c4865909322896213844c9447066c7ec45bf84a225b2130c2610b7e35b219dc71304920d2a17fc33b05fd1a8e18686a294430bec63b4a1f8ad238521a7c299069e387c7d346178bae437c6e386168eeb0a7c38080f31ff61dbc3ba876d105e117430f86649437009400a80e4819b1f1c0664a1985263892338c2ad0ce109f6078827c8e9340443a4810c94270a84180836e941f044403a4a0d8bc606ac2f34a0b83fe369a284c5090aa20dec018461d8b4a178a28dc1fb042a39442ce8005000207946c290bc8a33146430e851a93ab01141c849cd93aa27324fcc3f71b691e660cf879893e300f485844498d8a1122257c47b0d0212b2224cf8b089212ba4f7c4f90e751af627c86bc93c7278c72b49eb87aa01624f1cb671fd51436578914a87533f94612402188f211ec763838f088a0fd469c85410a1a00841d449dd9a7210fc7208f6284c7032c13149d593aa298437b8a5e93ab1c0c37e8a72939b29dc531870f14e926e636284ae87ef11e41fb851c936f3f2478c49b58da217324d8c2951c6126be32a844c93531a9c3598e7c8da31abc3608e7c81a702cc23984391e861ec43db8d890da236dc069499f8d02398a4cec1eb1e55265e01e86c51f1617240f58afe899b133485641b9832e09040dc45dd833617746b247eb8f721d4c3d88d8d1709124621c837109221f9c3f5873f0f6a165c7958edc931701cc2b191189313136c23890988fab1f54883497d8f622e941cd405983963af402c41a18b32100c0fb821d1062001400081a11f7d05b679a8765006a01441e0816c86a707ac1a9497b808a384a4bcc60f0c0231d48278cbe92ef3f946cc49758f9e363485e497189b23afa4b7c051080600e41df90ee899710ac26584808ddb1c9c376496d8552067c0e74127a112057c23a80b3024e1d8a1cdc3b10f621ed41cd87d309b202fa224c3f508923e8a491c03d124525a60288f2080cf019c2a583a892ab17f47a8911892470bdc83249018a1e36623b0c05120e61d846d548a58b4a458241cc41d083608a48078fc4901b014c87d807290070f441c947f983de331485b47f787c6425221ec0f309fa120c21e47dd8e3e401a3cfc2ad0e62261219fc33f1e211e6619f91808c93193c88a43058c92382c80542898e460c141b7426b80ea0c041448dc104d51bee32882a704e11b5e182872d06dd16fe401879885ff0bfc73f41c5839616fa02cc1c500b601643cf41c580fa01fc0e28d8a8d43127c22646418b3e101c3e645d99b1e332a2e8c6e11d35139e1eb90ce884b13b40b38e66811f00d40478eb123750c0e1e28dd483433614666417582963bda08fcef70132052c10440df93520b144dc40dd8fee004c1e38f0b0b5a0e441c984251d8d01d608f807506020c0c15280dd012a037c6ff40dd80ea0d941b081a10ba206040ba830106060c1485c80dd09cd174608f82a5022e37fa2b9c1f103ee2cd22b3c3d707a614c22b2c37906ea12ac22a43f98d2239f206ec0dd07f115761eb83d30a5d15161ba85cd0a6512be4068f8a891b1bdc4ce4485872214c21fccb2d03de304a178cb47026a2c7208fd07d023d0676491848515cd05d63288075054a05d208fc075054a047c328817586ca19c208fc11f030205d40d0807506c2304a0bac07506060c1406e411f87f206840ce807506020c0c18282a5030205d408f80df012a12320bac075060242fc0ba81810342067418182f1060a12ba246c48d09cf266c4cc80dd12ee265a257c48d132225640908970891b0374245ce5f16590fe61b2807486b70fe486342bb909e2caa137ca1d18ad06860c0807506060c1483e84ae833b01d418083050ba103762ae900281ab035409c8135164503565b2813117f5033658f813516a501d606e818102ea05ec03a8a0b04d61dcc257819d034202f406f80d50ed603342ae85731bb600a45a98137202503360668fa92126228c44b88ab114e22944c5848701ea1f7203ac2a5167e01d20d3c8590482214a03ac76b02f606043b984af0576069c13789b9057626dc1ad82bb1306060415d89b100ea0a9406e828506de123432086f512ea208c412882d100e1fc43fd84e719220a9403a80dd050a0dbc37a8195057615d430482410bfa1a744cf86210aca14ec4da426f834e0a9403a80dd050a0d6c1b786f502ea09bc24686410bb220e44138121091605d44bc448b92ea04844b7426f82ea25ec1ad82bb12f9069e3b989d503021dcc4e8835b02ea0aec3b981a71472048454441a786b6122c152807501ba0a141b786f502ea0aec3b986370a8a0a7435085710ace069c7b685d8834f1dcc152890312022a14543865b034e09ba350c6f5091618dc86c88250fe226bc2ecc2d70d41151651b812114790d6e0bd877312c60a9403a80dd050a) (q (ReplayFast.packedGroup 6 0x6fe13d8862837706fc13b81ba842f110410b427b86ea110463f8249015d085e1ba8c7e815f0acc057864b04f60fcc1bd837500360de4014802d1b463d6472682b111121b4475688bd042e113445f88c301d60b140648bd6815f09ec15980af11d609a42d88c5d07e60dec1bb86a10dfa35d42e5858f05fa1a8c38c837506f224fc4a2890711f21c7427f828f058a191c49b8515100a1d2c87080bd0e1a24ac32a849f08a91c360648263112605f445446fd98ba25b458d46a192da317458d82b311d60de45af427b856625b44758c5d07e60de4460827b153e2c6c33f8e330b9509ee4b688c10566317413d8a8d163509ee4b682b311821a8c47785c7122a191c05782690b6231741bd83771aea0d0448b8235200e13fc2e985150ffe201c29d827704f61a8454689188d4312c41ba83790e2e244c26289110fb6243c32a86a0856725b44758c5d056623a457f4349929a1bf44a542b392da31741a488c0815f25b462e80af11820acc1a4c71311950ace62e896d015e2304159864b0e0e2a3c46642b391821c64464421787e60dec01486851d5a0aca057c96d11d631741a480af0da223a447240af86921b444b688eb088231741ba8023154223a410b80af0e1a1c544a5871b0e0624e44ff894e8e2b317438a870f0dfa27fc4a6470d98ba246c48c86f70e1a24744ff8912869325b4475844118ba0dd41a48aa111d223944da821691d30fcc2c385c8842f28e410e821717210d264b6844118ba0dd447488630692302a474c37518e6218c62e8719048623a4546c2b11b4525b64758853151a110462e8375181625b455085fb186925b61548333033e08bc4b68f831d112a861f985e50afa1722546c8530552110454686d106dd2a7e1f985870b952a3619b8b3318ba21ec37f88828e2b1c3c38a8936936b008c6e548eb84d20dd4671466f85023762332c37b06ee245c71a88c08ac7131423242698aae0fcc7578c5d0aae158c1bd83770cde2bfc58d86d10cca15a471a856104d224522b4c9450ad224f2337c55708820dd462e860d0be6321c475860b18fa158c1bd83770cde0a041548551151a2512475c3f306f60ddc519466f86ea110462e801b005a0dbc52f86d1136a2cd45a18a13060e2b840c084f701ca29322b1cc5d0aae2a842b18a9f0a6e11041f9860d0abe23ac48c85e5055246722b1c5570cde2be4156856311812a862ab83f31d5e1564134c34718ba2a841344af9856219ba134c55715fe09a449f4aa18e323172134c5c704d12a3e33f8e7c951703245de4a298dee21ea472ca2911c923ae1ba8377190e14e463d477186f60dd4545444188821dc41bb837b0a9a0fcc47585c9151e315c2ac8aa10abe38bc49f4a8f87e611043b888eb0b920dec1bb854d127a315c55085691c5e2512475cc5d08821dc4134837706f615341ba85310b8e193457f8a8f04a62d444758aa114d333ec10e8b9c91d723a438588ea8ee31104534877118ad2a3e1f985cd049e2bfa534c3f31d5d19be1f98e010cde23c632685c88ee30fcc53487710a6e17942f185630abe156449f88c9049a199480447718ee229a422083f318ba0dec1ba8377151e38d42a88561141a23c449f866515fe3cc47428dde951f0fcc2f18a8f201219946d748f198ba1c2c2ba88c50cca232a3b8cc5d0c160dd4615466587e60dec0148ead0cfe3872220ca6906ea11043328203165119961ba801b1b7e2ca2220c44106ea306a220c37508820fcc62e8c2b15f217342e4887f06ea08ec2ab8c2b06ee30a40f58c5d11e22df44868ac103960ff400d80230d3230bc33287711dda2e52332c1490cc92e5638888ae921b00d41dc8e590eae166a478c37506ee30a403b8b5115822bfc1dc876b0b0a23c449282dd12192be61f9837506f600a43498ead185e050c5ca84e101221d6c6db8af8972b0dd43cd4b5f8cfe38ca5a8c023049e372a5a1cb43126e1c2c49c4b4791561c2c4544b438e221c5c4a5491f923e1c444924b2d89b222ba591c8f30e1223ea220c01b1f6611041ba8b4496372c6c383871912992c863838713129d2c6e48e86ff12312c5e383888295ff2bfc48d870b12312bfe38c871312952bf638c893695e33174558c87b0e1621fa220cab118ba11041f985c90a460dd400d8379005a1074739841b089a1614570812f1e022932570cae10e161c4c454817f12312b86455894b02fe1c6448d444183d6008c00d8da118ba0fc41ba80290d2611047428af115c22b02578c37515cf04dc09c8cac95c30dd466f803506ea024c3ad8db71cf23382558cc5d07e60dd41bc85cb0b9a38cc33f879b11c21c1c38286ff11aa235c50488dc955307bc5544aaf8812146a4dac3f31369049615b8124955b19644344aa99e8e3642550c55706f60dd455088c70ada15d449e8a8b1289242601a890895430dec1ba855f0ac615644648a8b11892a7e2af856311912a3e1f985e5128a0934546c575118d2a2e32685309513068c2aa4a8790ee17544414a858f6236347dc4a77803636fa44fc89f05d237cc48d4a7591de0b4447f4a73918a15d449f48d1858e0b144684a71803636fc183809694d7216c162885e87070ec401e83830e861ec411f906c89670ec401e84b3204929a61f982011369298e1ba8377033b06748bb4a61805e006c011802d10d9297e0a5809681a704cc0694a1586f6) (ReplayFast.packedGroup 6 0xa9421e40c78e2a09da057cc5d04ee0be41ba80c7015e1c0c48582c9069228546554349869218f4254434984ee0dd438a82a5042d02be62e80c704ca0c3c13b812f05f202bc48382c906922854368837506f226bc386434984ee04bc0578375003600b436686c9093e23e4076892b01962f5a17cc277025e09940578c5d06ea006c0168d7d061e0d24063868505f2280407684a9125623e406582db0dfa28545eb434998ba09946be830f04ee04bc0578375003600b448c891d0dee246c34282f9140223bc0768647121d0c3e3388eaa84e3317404a826515fd031e1a4870f0e06253a04ac55704ee31741ba830f04c6195c54782a5012a1c0c3388715042e09c424f8895125e031c5ef4715825e0aca04ac65704ee04bc00d843d012a0c34139443d84ca317432b8a8f123a1c04489827706ea0de41bb821704e2127c27b84ed111a243c232829f0c76031c21e8910854b02bc13b812f04ca31741ba801b054a1b341868715012a29bc38188d4854b218c32b8a8f005a04bc00d87030ce2127c07382a504da1c5632b8a8f06ea006c186809514de2382131c277025e099462e801b005a098c07686550c7a127c38a8a8f0ce11c564898701151e247231ec277025e006c01680ed08ab195414ac37506f21132131c27704ca02bc1ba8379095223bc14a863d0ae61b341619011104a1e5c1318455121d15ce62e826504ee04bc1ba8573123a1c04489849f121e032c50a8bd7059e227c47f45738cfe0dec1ba8379067239f432a890f01962f5c1678d7b11fd12a662e837506f21c0c2b984a90e27128c13b44a984ee04bc1f88375095228543898bd705b60b2447d88ed09da2c62389c7131b0235ec38a812111da032c48147159162032c45a4713925e032c47d430f84ee04bc1328c5d06f60dd400d8379005a24641878713093e24ac36488f901da0b6c06587148d93317413b826512320c3c24f892b015e0dec1ba837905f2241c16486c904e2224c063871586722f5a138c657054a09c2364c12f003600b438a80e685f3195c34282f90d911c561528657025e09b4368c37500361b42389c37506f226bc05786cd04ee04bc1ba801b0e1a1b4618680950da11c36097801b005a03b425146fd925602bc13b812f06ea006c01686c70cae23e4076864781962ef2251c375025e006c04b8216861f04bc1f88375003600b433889370cfe39f432a8657095203b449588f90912032c5f0427784ee2134323830f0ed6055437d430f8c8e146413b884d015e317443d870f10fe3174251830f0cae386c33846d194de2372323c26518ba191c57f86470a3209dc4268c5d09461a8638e8afc8ce319c449d8703126d19c638d87091299191e323884d04ee128c28c80af18ba192c1bd837506f20ce473e8a2f0d0a2c8c60d82c5120a1c2448546478a3209dc0578c5d06ea191c61983750e3a181449c84f7185519be2ff8c5c8c8f14642b2c71318b9158e387887e8a33099443142778a3209da291c37906ee158a28ccc5d015e0dd46728695185d09de426887f015e1b34188837504ee02bc366831114ed110632d85328557193c226427b86f60dd4326853284cb09ec0bf82650036025c057837513ee083c42b427b855609ec28c8265015e31741ba86cd13c224e4382894e855709ec155814d0a3210740578c5d06ea148c220427b855605ec0b8826504f6155c0578c5d16861b340a484a51c4e191c49b88f3111e22dc2b289268c8f1c5c43d456581e20a5406487488a3309940578a2f055a31741f88375130a129c4f0887e8557099415582a1005a1464507801b1ee50aae62e80af083a0dd422085191bba099400d802d01ca03b428a82ab0c921954364867f04ca02bc62e828f0aca0dba28cc265015e0fc41ba83790a321b3425485738caa114a2b2c3f30bce0dd412789f71469148e13283f30bce0a3c0578c5d06ea0ab41b7824f14de235c38288e08a33317400d80970a3109960578c5d06c2099418083070612145453885228ac30fc432785648a470fc428c81810a4612b43cf8ab08a4714641ba821711562d1c44d88851bee1e7c30388a301922f8a28cc3f106ea12ac10b88ab0e22229a132ca7706c202bc132451598ba006c01680e501da06043248b42851f0fcc1998af684ef0a3c13b4441888218142f68cdc8883336c2fc8cfe85e316e446c42b38036025a132c85706ea0992147c81310ad09ee13d80af06ea0d84641427b815e31741f9837b06ea006c0118377051e09ec20d82b31c6a29941298e431b9617946df89f7119e237446d855f14d10ace62e80af06ea09ec20e83750036008c1bb818100f6357a147c0af06ea320a13dc27b0bfe181466c427b99f2182c66d427786ea30ca134c56114e509962b98ce4842f293417841bf81ca114a057c0af11d506768b1819c815f06fc1f980af0b92148c3388af1015f09940578217048a215a132c1bf166611040df83090cde02bc0d885c704d216c462e83f306f600a41bb858f04ee15547eb83332336284c14682ab1d5a0acc13289430dfe24fa132c37506f2191c28c88050f961d2c4128265017a09ec14784558caa1152159c8f90dfe23ea147c92b0dfe24ba13dc0c90cce224a13bc0af037e0c2410b844107e60dec0148377066e19fc6ba8a1306de0aac7568f1f0482006c01680eb06ea238c4458a8b11cd))))) (q (q (q (ReplayFast.packedGroup 6 0x189c1a588770bae157c33088231056201c40c90df10e63cc429985890b62219c209861286970dec1bb8a88864321641218321018e1bd41f9837b06ee21ec31b8299069617940d185510aae160c2be86631546114a1a5c2990c6e031c37a8f3910be0b2c352834b10e61eac6b7882710ee157c331446990b221fc063837b06f211a437086dd0c6613cc28ac8630486031c0a883f1005e006c011802d0e7621b40df864f10ee129c43485d7090e3282234c85910c6090c19080c7004605441f983f1005e006c0168e7708d21cec43681bf0bca21dc79c85d710be323c65182cb09b631d41bf8ca088d3031c37a872510f618dc14c8846821f160c2a8410387e20de41bb846508d2040c26940c98192043a289c37906ee040c23644e98c8618dc47c44cd803605ec04b44c98cb614c2254cdbf087b0aec42b43ed86f20ddc74642f187da0bc446f43ed8b7a16ec4a0415182a221fc1f681cb087a0fe2229c557018e1bd41bd837710e616342dc85550ba6185221ec557018e1bd411d8411083616242c5858310e621ec43b85b90c2e186442c881704a2209c43182991f4d0fb61ba837707da357c53143ed86ee0dec0a88e3510ee21fc06386f507e60de421e83ed09ea107420d84ef08ca21ac22988730b9216e46a8445380f22124035837b06ea37b42b3812910f618d432d8869021e032442d443d8abe156443d877110e50fb603b815106ee0dec71a887f07e60dd400d843d049a215c6df85cd0b7a33e45b583ed009d10f643b83f306ea006c1bb88590bca175c67d8d3d09d2013c5b68fb30a5e358c1a2c5b910e5054611d885310fe05440cbc87b06ea0ddc6048575104620fc0cb845300d60fe420d834507bd065e06386f506f60ddc13c8197033212a442c8877110635cc2e9900c868b30244178e0f105620642ba8637053a031c37a8411083a106c3d6861909de174c2dc88730af62a1c3948f3910c610f442f4151818e1bd411d83450aae06ec1fc8411083a106c39887250afe218c441815110ed0fe61ba837707b6219c84283f88377155c429801b004601ac03f85850afe21cc43b863f0b723ff40dd434586ea006c0118377033a214c1ba801b00460ddc20d83df00f63734326834510e512a61bd8377032e066442c8d7510ed128e1bd83750c6a18fc31b8533127d114e14e845289430b7416588ec88a706f470c8c08887b0a5c18f82cb06750fe68108aea82a319e4192815086ff053c35e41b98aea06e2144c33705110d5615386d686930dcc32042e185c229ea193c03d07090c3e1e989d4860f10ac26642f9866e4682063c693018d0bae01a859a843f00d410f4191878606420dac1b50f390b9e2048ee085ab04648d242b39b123a52149c5990a2509de1418b3884cb13ac68641c386e6465a0dfc37b06ee1602090c0c710fd03c64668949128623ec2dc829104c1039e439886706fe21a2063c21705f20fc406381bf02fe12b407380f1020b099444140f186aa0b0c0bf802d037e06040bc82ad0046148c082828b032a388442f8f5901e222c4090889a81e303c4090885081e3228c44b8885064e0a4c07887951431039e0bf802d00360604073809709b20e8c15240c785f209941f8837906ee031c1438337066a0cc413b83551276242c45d84d30ca211b447d893305a23b8a063c0c714ee31740e183f30b9a0aea0e1c71111ad031e0e182f9055a0dbc62e83f1060e284c25585150ac2107438888a7018e27cc5f6861117a1070e0578c5d06ea006c011837706c2070c53b82b3029a3ecc129817b083a01ec16a83db123d070e62e826505ce0d5c17c82ad0386408c37641c385f20fcc1bb81c3049e17942bc85c91de2070a173c71112750b5616a86990d2e2c341da8d1c85ab32fc65b869507620efc57941c386c20be4156876b038605ec4c283f1003600b417341c386c209941f985cd05f21dac0e18d7b07e212ac28a82d485cf03ac25381588387238447d82e703850b5616a81c30746226216ac2d511320b5c46942d585d60b5444e4217842e218a17cc87b0e163172155c19b10b10a96530817f10990996132887f1452317213bc3f307e20cc41fc42718dfe1be44a54265815e31741328271037e0a941558dd7141225041bf827712490aae37c8c5c84ef15fc13b42a58df224b213bc6d307e6178c62e86f9128e175462d42718df21c1449c4265842e317437c891a842f159443f41bf86ea006c1bc802d0c92193c4c28217054e06fa10bc37506f2128415540cb86861322063c8f30196249a057cc5d042e02bc5908518815f031c0578277025e0dec1ba801b06f2025c19c80ed81da04c40998b3c81db2f5c09b8b1c818f1c4c057c0c7015e09dc097801b005a03b432480e4842f085c05782638c962a3a10bc277025e006c063802d015e085c32480ed07e212b4251421784ee04bc05780c7003600b4072871307e20dd41bc84ad0c9e114a063cf59015f21ec10b80af04c6031c2548657151d098e10b856318b9085e1328c5d15fe099448c80af04e22a3c3298657122a098c2b8855b0cc9031e0578277025e006c01682a501da195454740af84ee099462e8375015e246448e86f71236031c17c830f0c7a085a187c265015e0be4477891918ba247437b891b061e09dc097801b005a127c076857285f3317413280af018e246448e86f71236) (q (ReplayFast.packedGroup 6 0x1fc05440af80ea317405786ff10f638bc2c5858701cd0256429843300ea0fcc1ba802f0036008c01680c504d6178c0df857d0b06106c0738867012a1cbc436841319ad0316147807507e60dec01183770e46401c0578fed1c5a179471a857d0b06039a03fc4b1096a144c4354075819201fc3d18075018e031443f81bb07f10326063819680eb01d473b821680eb01d41b2812080eb01fc1508151019239dc03a40c99102041203ac0c500fe0fe400d802300f6045403a40c7818a214c43f80c70dea01fc06281a305420fcc1f8801b0046069c122833310ae0c047e985c9068a21cc15c8cbf0c7e217c16b867b109a0a94071817102f605fc434885100f62124253848705362c3434e81b304fa20ea03fc19d10fe031c06281a306ca0314429807f10f6067443f885b01e2155c06386f50192091442b81a302a206f442f867b1f0217c43048271196e220c394841c837b031c37a8d7b1106082433c85b11f0103260ce80c510a6091442b81a3034e0ccc42d887f02a20fcc01182c301920b4442f8d7b144202a40f38a0d0465067603f8197818a214c0cb887e821f00f47d240f1818a21fc06383750036008c1bb8e770339032643f885b05d2213203fc0f10c9a0dec1ba83790c663cc407880c500fe1614064407f8c9a006c011807f00f616146e640f181e20fcc2e4815104c2305a078c0c500360fcc2e480f1058605440d190d3020a1cc4087820d012e05c41f985c9037a09861a2887e837b0fc42698023005e006c0168c65110621b40cdc4b910a1043e00d83f30b9205446df82f105e503c6062815107e603c42e6827b03360bc420e8c1703461cc409040f190fe0fcc0cd841b037a172420e84d9018a05441bd837906ee031c3928731034631d413086330c6a19a47be806b04d61534078810f118a231c2ac85b91949043e148891711de290408742918cf2031c37a8297064a0cec3d387a9107e1fc4806869f0baa16e449e426b87e6006c0148023005a0ddc50685090bc509860a883f307e2006c17d8690837b16143b841a390a60924431419b818a0dd400d802306ee0fe403f83d90b0a21fc2bf885310b621cc1a288770522190c130410f821e190c14880c7127a24d40cc87250e6206f407889150f0e0c943d5833a821f16e460b40c988360fe2062c0c9018a16c443f815103360844087419b819203142d8815100363a7a064c0c9033616fc0cf815105520744199801b0046068c2c482af00f9068e43f834501890326062887f0192068c1a240c984d621fc063873b03361cd41a080c9033e0544011831702e6079a135c87f018a16c40a88465021f16f442b40c9818a043c064830b0b62054400d8452839f0dec1ba8440821f0fcc1bd82f10cb61512064c2a3018a16c40cd819f02a243040e786b1042103161f9839b0b92031406482a31fa503261f9839b10fe031c13585c903461cd40628d7b087a043c0628cb702a221fc1f9839b0b92068c135819b018e1cd41a085cd06f2081c74486db1c66074c4bc8c56818b066c43f80c704d60fcc1cd85c903461cd41a0837706f635d439d86f5033e05441bc80230586079c74483ed0db605cc23484e9062e37e471982af0cb2074c035887b10b6212442680c9018a26c2234c37b06f22e021cdc01b095205441cd801b14be082a232c01b05f70bec229c09704150e6e0a88209073510f62508a748737006c6df82f38562215a135c19b033e054415481d10aae16fc199887f018e1bd41f9801b00460e6c2e485cd11d2162443d807d04d6216c21e82c305e63e0433d885e887b006c011807d099a081a1cdc5bf06ea006c011839b14e2133465f807d1cb637741d78d4317ea034c672439b841610f2158ca47165d0abe0cf8023055e079a087c41b06ea0ddc08783df0b1621ec0cd819f02a2043c0e7828d10fe106c063837506ee0f7c2c583f30b121724251839b0e6a0d042ab84f5083a13bc20886f50cc620ac40c82b11ba61bcc2e983450c250ac60cd819f02a2043c0e782a310fe106c063837506ee0f7c2c5858907361cd41a0837b06f2197c31986db0461043e1cd837706f2107443f80c709de11940cd819f0836043c27a84110dea05441ba806b07ae01e40e8827f051a0ac4151873509d2114c2ae8f31025216c437985d310f603247ab86128193157c49888f71252032444844538336067c0a8841b07ae0744158810f10fe0fcc2e4842d068a3542216c5690ab2157c49f439b883a21fc063819b033e106c087815107e60ccc39485e30461043e1bd8377021d09c61388329070319f4190d1af1f750a7e25d859483370fcc0cd85e7069621fc441885910ee031c37c842d1082202c41390df10e6068c39a873310f618dc2af8663053e060442441a38b0e1dc20cdc19b066e085c37281a30e4a21fc19088628347066c1bd8379066e085c36f86330dc621fc28a88588337054443f80c708d21ca439380c70dea008c6e583f106ea00bc00d802d10b221b443d863703460d2c229887709621b742eb819b0abe19844118825105a201c3f887fb21be14ec29e88730c42138c20988670b122edc67d8aef07360e0434e44e3818e1bd41bd837909c618cc2438aac834718dc06386f507e60dec1bb85d30bca068c2a885570b0615f4330886710e620ac20985b91032184a229c637018e1bd41bd83750de6) (ReplayFast.packedGroup 6 0x61623b8ff882f7081c7ff4153979a054c6c34171836625520a8c7b320023a0a090c01b0b4a02244fc8f4e823b18ac2404105861a2cfa081c4d90d7214842948d39095604bc2538fe50b9a07ac0488525087e3ec40819161088e307c62a810506da19cc39d410586d21cdc36d8105079e2fca082c7551b1211d4587410395ca0da436e86730e6503d635c88b903d6471c61c83f5120103c60af840d02723e72073c6591d31038e01c8386819315dc6e48a44818f006c7548eef0ddd03160b3818909a204bc2378d96815f0f141d38e050749025601a880c80ff441c7cc87ce80eb066429d402f823a2fd2016cbc318a63d2c595402998ea04ec5e840238ed6051c37d401b80363174014807510c6008c38c826310f5008e00d8c5d00522c5c431401b803601d41bd83790dea1c8406380230a6e00b414c802f0cae220c5438325135218cc33b86d51082209c04a8170805f006c03a8721110600b40118537018e006c03a87210dea0c9401780f101ce19f442d8a870abe0c82017c02d00461bd4017885b00fe2104413855f1f7501fe0638325005a0a640118537003601d439086f5150e217c2af86d51f762c9c310882305b2201c42b853b05fa0aaa017c0c7064a00b40118537003601d439586f510b60a641bd8375058a2c9c2ab9135085900b600d80750e5621ea011c01b00ea1cac43d802d004621dc017807f018e006c03a87210dea220c42d8853064a3eec524882b05b229ac3c4885705fa06e442c407f805e01fc063801b00ea1c8437a83f306f60de41a5857d0bce1aac057885b10e6215c16c8a1e815f031c03a82fd049a29ac63a407f818e006c03a87210dea00a40d180f10696039c441885b0ba60c7c1c0402f803601d439080c70cae0dec1bc86330d0a041433b86f506ee00bc411883f110615bc36a884310b100be03a865706f60de431986a9018e0a6437a83750cc618ec6e988688047006c03a8721004500b600d80750e42155c011c0af10ed006e0148863005e006c011802d10da01fc03a80c50e36032203fcc5d00ea01fc35486b51cf901fe03f80e3005e00b400d802310da36fc04b8075083a03d442d88870d4601ec1fc40f58052218c38e8c5d00ea006c6df80970622040c0a8864b01e9040e03a801b1b7e025c18880e7058a040c65b40f58052218c03a837b06f231d431982c50d0a217a071c02910c601d400d807f1b7e025c188823b1f66038c3b586cd145e192c42d86f5110628b4367841d064a217c33b812080ff00a403a837b06f201fc11d886301c6192c07a8c5d0e3e107444183250c6626a435586770d0a217c090885b054e09b20b8c1cf10e5038e017802d0036008c436802910c608ec03a887b0e3631740a8885b0cae038a0a8c02910c621ec14c871b00ea2c544178e0f1aee1ebc428885f05fe213416d827482430b143d78cb7197e1e9c2f7878a80ff00a403f8862820718244d48cbe81cf01d442f82fd0486216203fc10318ba01d44d4807500fe039c188821081cf040c62e807506f60de407886ab1352048432b8a2d01cd048607883790206317403a837b0d5631d44d4807f11a20484325827b145a05c4469412181e20de40148c5d00ea0dec3558c7511a226a439c8a8f0ca604840b888d902a20c8c1a7417185b20ac42dd88f482a3234c17f88ac824323e416c88dc820b0c9418f890a820700a408186a110c5040e03a864b01eb031443840f1848e215a073cc7510ae0b1c42f40e3951e1ce2063c02910c5025631c855b0cc501fe03f802f005a006c011886d012a031462e807506f60de435540c58052218c03a8709151e220a04ac02910c601d435b871d18b901fe0148075005e006c011802d0312207442f8863109a21b41648455197221a2014c0c5012a01d4017801b004600b443480e700521dcc71382a10512212405e8883018e0d541b7887b0e5e21b403f8775020621aa063c0c500ea00a415082891106039c04a88690ee6038c426801b012e0fc41bc8377050e0cd48c3818510a211b424f829f10d500a60738075012a21a432a80e3109a031400d809707e60dec0178029004600b442d8295093e21b406380f106623ab442f820d059e26ec42b40c7805e00b400d802300ea02544348655052a127c436848310b61bd4391888300fe139406340f181ce01d404a88690caa031462e836f055a2a3c43d87011105039e03a809510d2195400d80e3012e0c2442b82950d8a0aea062c36d00ea039c32a8a8f0189039e04a886881c701d404a837506f221a432a84a50899031e03a8c5d162a1cb443d40af86f60ddc135854c812b01d41bd802f00360de4011802d015e3174063867f012a21b438b86330193192c43d409580ea031c6c088510d0621ac07a8337015e401c258867f012a06c41bd83790c66194c32582691fce21ea063c0af018b317403a88830dfe2ccc43d40af812a01d4017801b004600b4391872f0e5a220c436887b0aea0a7431d807f065a1b0c42c885f06660bd203fc07f03350256219807506f60dd4017801b004600b4429809505f20d2c4418877150e02bc37a872f0e5a1074436887b0c76157c3308823100e20fc06288730ca6031c2c489a90a55031e03a802f005a006c011872f10da0be45438867082634ca062c34b10ee01d417c88830046177480e885904f2094419982370db2))) (q (ReplayFast.packedGroup 6 0x57602a81e71b264154846815d04361f7a0d8cddd17e900a60148011042e06c402090c507fa0dcc67281db8f86307a0d8cac106e60ff411b8053053a00dc09a80b308e606c40a581db12b106c620881e10e9e1f440398415036213847f082f11a01076e0ed8ed70ef61df40ee429d87fa07ac0ff812d1865085e00882030132085a11bcddd1779085e00880291bba2ef40598f8f025e11cc1fe837304663cb410b8c35053e2df2119c09b183d085e72480b308e60ff41b98f2d041a30c417d8c3483c311cc3bc8fc3232100460088c10816b014c3bd87510f7e262a008c60f182200a4008811f0621004619a8011005202d4024813518ae14945c1839502ea10cc6df898903d617f462a8c1f18b60be415987e6816b02cc05a804121a2306c5be8e291f0a1df43ea8c30816b0e5c20880b515da074c1ee8ef5130d004619a8217002202640ba829d0411004605980550bfa0ff41b982330c123cdc3b18d8d0ef23f743e78ed70b2e078411b8011006e2c4211bc301211508ce72480b300aa17f41fe83731e6e1d8c3bc8fdd1dae07843088011006e2b2c568821115a5085e19a8029042e010418890d11e6e1d8c3bc8f6f1dad085e18880b518ad04367e18be281a7085c883402998a600a41fe83730466034c1fe80390c02014c23985ef138a1d3c3de87d1210601cc8149119220e0a6c0cc80f3021a1dbc403876d0c45034e1fe837301a608ce21c8473175604d42da85b3147d034e68483731bba0ff455b80410f8643145dd40c39f8e1ec2014cc5300520cd47a187b50fa602fc27080c2805300a4035837d1bba10441cb844f07b608cc21c813501a6285c0a58c1e846701ac1be8ddd179e2fd430780b517e500a66ee8397005208cc580904f1a8508ce1be844f082208cc020904f218a32fc0698bf484670df41ed89c908722aea0f1c055046d030e069914d018500a60f183211bba01041198f850052304a119cc91179e08cc26d8c9283c70bfc6ee837d089e0cdc7c281e3064602cc0c78ba683c73e140f1813501a63d0c21c8963029617f45c9897d1981078e7c28ddd16ea37745fa80411bba026c6df81eb03c62f6219bcc5308220cd411980d30186136c0d6836519750cd66ee8bc2805300a411980d30186138463a8365193500a62398ddd17a62dcc04d8dbf18ea00a40f581a3041a2f541088c9a8643377456d8ad701360c8217fcac90822462c04d8ddd05fd0cb67a187f30f61063e01f85fd00aa0dcc79b87630eca1ecc00887bf20ce0e140c790550c1e10ea191cddd1789078e15b81e2856300e402983731f6a3c942d9838482a3183c01c896f1e6e42d41c287650c8a1d443df817120e502d66ee8151016a2b041588c0b00a6026c5de8037186a306c7b7822d1db604ec0f682b305721d343d0807305da092461b836b135502d604d8ddd064602d42fe8c7501a62ee205ac09b1bba02d463a80d3021337745e740b58072014c04d8bc31e8610e43d887b90f6a1d4c3e9908300e6441c08481b3064a1eec88c853707fa40a42d8837304f208b430e846f05721a2439f85a10a76203c3f1845d0842187c05a8e3312aa3c140f089b2864b034c613432381360bfa190cab901a631d217fcab701a62afa17cc0870b4a09e4237819d08fa38cc79785c882a32e0c0a882b105f230d20a8c373064200e417f8fb90b3e1d8c82c815108690bfe2d882ff220e2f0c7a1896f183225f460a432186462ae41908a851e850c8e79b876320b62ada190cab915ba3d0c4be8fb515b10c7e3d88f4286231824619430d8c1e302a185c60f18250c268838c648603441c27082e79a960b9c6ac42ff80721f443e787b31b1a1eec85a83851b26415421b8a2285f30be4883908b09c230c417dc211186d0be63e78d8d1e6e302a17ac4db17510a960ce82a50d9614fc7e042f39f06073475342f18b621f0c4f642e99ef2441a0d1c13b03450a561a18fd6833b11fc2d6825082f716940ce827902f62d9c14a4153810e054a16dca6717050b5e090918a85a316946cc42cf856e26b2158c5fd181503de62b8b8907aa01dc07b9164855f26f45c442ad86fa0b8c29783dd13950aae84d8f671dc90a961318296853f080c080429d9f12315a14cc5fd18b50a5e6d8825081ef010407b42958d8a1722148c2010d5e4022147c96b097e256a144c2630901006e00d84ae850f006c4cf427d8036442a13dc01b067d029600d80a484f3006c6da427180363132136c01b0a3909ae00d8f6884d3006c816426380361a02130c01b2009094600d83fa8063006c01842478d8a027e1fe809f03d61d0c4598c390866136457a409f813e1f4405f84d9117109163de87b3064d090e10385ca82f7006c6da83f702f508de8358f4880170854005412d8372307a005c2b708ea057c75087630ef21e34005812c84670ec43f642179a0e1f3a108c5a505cd083634c84e11d22422a0f1c2151e6e1d8c3bc878d1c52002e00581e283cf3c3477341cf936e426a0dfc01b1b6a048423c847b1f620f820dec68f057d06ee23884db092506e61f487c28243006c2d28db5010e313409083f70a7e17246cc8fcb0c39069e09d82b30f621f9c1c284930a1e3cfa0d1c59f08e60adc3c883488143014c23b8e6509d6133c0ad8459014238dc814419d8f9214fc09041278266049a0cdc2031fdd065e19b8723200d) (q (ReplayFast.packedGroup 6 0x77c001812a814316946928eb304f1001e00380a0818b1ae416884f90a5214841c490ae800f001c062882902720314003860f077617d40868c1118a6316c2d2916106c503160a8810d02e2169408080c5000e0edc62a910705ee1f3a0a8c10d02e2040400383b702a105c6003815d8bea316a062c101018a043400385f5076e316c62a8151842204f63058c5c821b001c3008c58818b001c08085f5018a0edc6298c5b0c0231642d29161183e07cc08687571cc104361fe87630f7a1f443c7410185b6031600380bf8c1e304203ac10305a101ce21f8fb10db61ccc39b836b0ce50166287832680231434256400780222cac00380590762013c11d80a700ea02fc6c8902500e6409c629407383d604bc0538c59020201cc76484c122d502fe1d883fd0eaa1d643dd87510f6a42cc8dd911b20c60c9c0cc829b09fe191428b4075800e01641d88a67009d016661680bf000e08ec62b80590772043403a8a9718a5016656380c507aa0164096c1a118b504361dc8c57000e08ec175890d0eae3b4c0fb8c591fe229e45e1813d183d03165638f8918b102fe616800718ae04341fe8373072e0b6c1dc8035017e2e0c62a8c591ea6059c8a18fed02d6149462d8221044a004c6b4828b072a0f9c2cf83671c7e07ac59680c4821b043416d83b9025a07ac0a88c5318b20ba42cb8f1a82a307dc096c10d05b600d41dc83fd115e136c629410d817e04341cb8b8318aa31647118fed02d6149471f80130729043608681f718b229e41b1410d817e0ff416d83b9006a22bc62c84df013e317205fc5ef23c62e0a058c077170501660228058813f14944bb80b0800f001c60840738762091a003c0111656001c03981ef158e36443ac87510eaa1eec1d887431036191430481712375001e039809f000e04b40fc81eb076200441c184b30c2208fc6c987631b1a1ecc3e78327017e143c244810d091504b603985fd013e315c1d8801118b62e0c179802c821b318c8528c20800f01cc2fe809f18ae0ec4304841106ba206c30882af0a1e36443aa87bb1b120ec41fe88b3021a31742d283fd076222cc26c800700ae3a8c0558dcb1d8a0734335836b1e79001e1d883fd116613641fe8ba705ea1b8430e8537073a0e64003845920c2056c26a410d975e3e146a284db1a99027e2fe80730762004462b810d013e1b1435c861118e228dc0bd835d17190436304841115520aba069c5a5048501ce0398c10816b1d5c3c687f880e70a6460880a100e630b40088c57016a05ec8c740b5816a3e248c740b587fa2b1c62983b9006a182462c8fef03d6396445787550c22136c3dd8c5d18aa31ac85940739706315c0698073185a3e2462c80b5182101ce0698011168a00447c48b59002201ca069c0a101a6043463f8abd182e24340f58fee821b2af40fb890c81a7028406980b5185a184462c8c5d0b4a11aa069c0d3182104260a1886481ef169474040d398ae03dc0698c2d1f1202d462c40f780222cdc06980110c122d5c0088b451f122d62069cac700aa0ff41dc80a101a604bc76988450eaa1d5c6c680a304820baa069c0a1006a0ee468483fd01ee042464f8c81193a3fbc0f580d282130ee402a8c5f185e315c7f781eb1eaa39641208f4481ef00d41dc83fd01ee0ee41fe87d10f9e1f4c3ab8d8d0ea2414a07bc41509b237a475f40d39cb222bc3ab8970816b0ff428d40a180222caa03ac75705d501ce3048b24802301cc73d8011077237ec6f1807398a600441fe807300ea3d0462c809903d605d40964073802201cc03ac3b1185901ce00883af1baa0edc0ba80990412149462b401180ea01cc0088397209a378c0a684111cf6307c09980b480e701cc60840758142004403a85b11bba10448c58e5b1bc6004c5b890cd1d9e2f1c23a80d30bde2f92069cddd1cf6053455b89c50e9e446c2f781070c0a1cf460340a18022053473d80750b6237741fe80d3209a396c6f18033156e03dc5e384ed13fa028475f84330f6617bc85a8be48143053404380a081ef01542d883fd06e60ac423a8f49021a1d8a050c9fd01420a1c47e40758022378c03a40d380e6042203ac0730022104403a80d318ea026c8c540d3a09a3fcc65f407580ea04cc008814d1cf610441cb80b587b6258203acddd002201cc5e78ff3179101ce304860f0022378c11d8411231600440398c570476104416b829880e701cc008814d00ea315c4f18611171901d60598c57031e278c3088c3680e708ec208918b002201cc6ee8411072e01d42fe8bca80eb026c73d81211cba2f741ee8c77059d01ce6ee8b71002239ec6ee8bbd02a22ada014ce4104a1004662980290022085c02490c507fa0dcc0ed807300ee11cc77b812f013207ac02490c51bba021c1fe8373197e01d415b81a3016a02cc76b81e10efa1f441f791070c16165c63682e7171102d665f847318062ddc069820d17fa3014279819d06da174203ac049218a32fc0398ef7025e02640f5823b1bba0ff41b982b7034601d405981e10ec61ef43e89107082a13840ae80f680eb2ffc4f58c0280e701cc04c81eb009243141fe812c80e701248628ddd197e0adc0398bc91dae2b3c01b80b480e701248628cbf013207ac0d182b708e608ec1fe8373036202cc76b81e10efa1d3c3de87d107de10542d084e10c2a205c4058b0700a600dc88c807500e5) (ReplayFast.packedGroup 6 0xadc4c1407584f2021c2d281e70a4a01d20b1c0871f4216940b18f5c82df0a2c08a40f78b4a021c7d0847d033a03dc37085e3141a1524117863306661acc478873482c7150c09e81a902e104f62a1861d075a1a2426541158b9638748b940d3804e021c7d0802b0b4a1b8430e854903f21acc2e4864d0e66130c3fb40d1828240d2067c5890e460972013c027188902864c78991058a264a03ac2110b9101ce02880f0804f076c61d80271655019e01c8190804f033c01585a5004e155c75d817b0a8618746ce8187003a20dc1d7807300ce2b04027821680cf16c4067802700e6150c30e85a51b3a061c00e8837075e05ec75d8f5d0aae120c0ed85d3006a019c1178875032a14f440487f1040e0b0c362899710fa071c60540738a8618742d28d9d030e00741d68d251b5e40243568163200d019e7ae82131d76155c452816f03aa306a013c02b158e033c013806718ae183c6058c5700e60742033c0cf004e16940338c570786265c0d7860f16f204dc0d5899d1f2d019e62b83c3011209c42d2899701a6143c19387b90ebe36440f585cd01421524756402780561694452806700ea07ac69290091b5e1afc356879b004e14847d880d11a7210fc0128015090a10c41d08d9d04bd01d678e8c57078639643aa87571b1a1f4408a813d2116182c03a8c5c827b315c305807317190456033802b1e3a2df465e9089042604f461840679e3a229462b83c30b4a0df403381eb201236bc35f850f0a620c9c7cb85010f6217946c68213197a04dc5bd40679e3a229462b83c303562dec09b806681a316947d08f4f0a5234e2013c8a50b4a09c423b8027027a009400e85290a42034408a41c78c22186a08ac1150d5a4632039c2d10a5214840398d39002a3e8204fc09f1a31061e2d2825104d22d9c168413d804e09c400e802508ee16947eb85e50dce152408a86bf0a5219641f184a7098a0e9a013c271004e007401285a50b921afc3568da5022b11dc3198461074e10c421f83e2819f00ac5638c531656076c61d8115019e061c04640cf822a3c7409e80cf18ae0f0c88381c183821f42067c47109b60ffc7ae8ebb0a86084c5be861d019e32f209ec115030e315c62a813d01ee084c78e8b83197a1d8c0e0c757152d061e75d8c2c822b04540c341af8c1e31d20c3c3bf006a061c1ff84db035e22ba0c3c08d0a86187462a86e1030d06be0f78c10830f30443088c5c822b0efc0c385570b4a00d40158f1d170601440c88cbd042617942a58115035701441df8f7b0ada3d520c3cc5702df44f4027416388c238ca08ac1eb227503ee13185c8819f1b4c3b38d8d0fea1f3c25e910708b20ebc785402b988a0ac401580cf2032183c62b40cf80ee304205bcaab03a1019e14b860b17190196013850a80bb30340f68c1c805b010c8288ec0805700ac0208f93025e434473d904f010e16941589019212e0b3c237802d188a315c61683bd18a6307c5c1820d18b900b62d2909720320174016847d09e603dc37081ab1b3e18740b780fb09a900b62d290970362172435381a3090210ac067402b988a2e0c158802d20320174033802b114a019405b40bf914a0742032c6c5029e44e416884f906ca41dc39b873b0a623734371907f2146061a015c2b1005a00ac80c8064816f074462b406598ae086c0e8402b80ce0ac4016806500562cac62a8c1f178607cc3fe406580ba16941388169004a005401380b7022a058c03240b7945620d45fc87d9035d00ae02e8043022e05247528a2b03823dcc012802b016e09ea040c13f053500b601682b100ce020405f40c58272428481340bfa0320232040d0190402311c898829d0446362c41a80c5040244c40e3836104760b0c04081ad09fa19d445089db12a62704227871904ea274486b87aa805b2cac158806717064064616802d011b02fc62b402da0320174629803d183e050c04687570fa200b454a83af1cea113c0ac8e6d17e500b61de802d0c16422c8838ea518ba136442e8c54805b0ef401641d18c1e293a062c5a504ee058c23185490bc2019426b802522e61b040fc408184020a7489890a5050a04a440f81472309019e7c481d105620f2402e90f1074e019c21f86e9010244e469786ad040e4022039c2d1018a13e435c852900e60e420e8c2cf056102066f8808103a20a0c23342cf962643c41e4805d074e14840738e750a690ace0ed8d048563076c61d42af82b20e8c42542438b4a3d8c4db8242853b089c1ab8258853713742389034835713cc0d5429785a2349428781eb021d06ae2d28e810dc218740d5818b045d0a560f6813b05da47043d0428b8b4a36cc128428586c2080441086bb1e62450213dc117008640cc0c1827b052a3c5a123cf3102021bbc525424388fa0e5485485c8848311cc09c90aa83bb012c0ee423f833a38cc6d7423787ba28ea110c2051f15086e1038d24842f265c10342119dbe098c7fa42098b42168a0fcc19d052d079e292909b084e149461290a9213507860a58f8e83bf0ecc7a541dd9fea0e520edc007188907360e9897e83633cc40cc41a38902142c217803083333d7c240862b0a61063e7af825082e33adc2f2411d84c60474365402f805e33920a8c65504c61b2a086c10d158904ae5a98b4508722c7a086cef5181d04061428e091b3902463bc8757027211cc7ee8d0b0122)))) (q (q (ReplayFast.packedGroup 6 0x13f44ef85d513b1034e140828300c6022406980fda12a0eb41e38de10bbe063a073c2e50b8a01d2069c04b0325028614182810a59011e0318165057245bc1b38483008e0e8c0ac8c1f12be257416282cb051d011e2e980470276307a023d16f0906104460f811900c6059415c836705020a0c853804b1066018c04480a1008e00c47d68fb70a59011e06980fd008e00ac10785c71dbd02864ae80a1031a257c10784fd059625ac2e286a703460942046c1bb04da17bc0248087090605d47a08ddd197e20541e38dd513ce149c28f82730a6a039c22886cf057e0eac214802b0a0a0d5c1b3808c84db2cac1368b83006a10042cf821d06c620c2136c5ef04d909d62fa8b5684e33794715426d902a06ec62c8269878e2a0462585250026392c4e742219992018c044804913ce025c7d682211065054e78e80070822054a12fcc2d035e316a121c1f5198108fe2088157198506be208800b18b2001c3008c3b01bb315c0d783c70f32150c231846101ba178c6ce86e71ad23b1c2c841af878e3b0c0d7415380163452006c4730802167c0a987630ef21f140068e2883eb07d40dc42378c02338a117c68f04a1088e0a7833911f9088607e8030843711cc09c905d204d08161ff8204832703fc23380310c62064a0f6c11703d9085e0038d0e8423001c5a6420d816a339a102c4030bb503d627c80f483f33044622918b00160a620e8c1eb092102d610c840f0b3e07bc05a88310ec607420f6c1470319079e1df8ebe83b7001c5bf41d1800236aa0e3c7550eb639546db85b721e506fe0038d148377001c61d41b5800e2d220d7c0dd1b85017e7d5805e8357103428d41a98a6a039a0d3c0211c8e2a0207bcb1301ee43c20ced0151d89066e29485c8833345c4762412583e604920cac0931f321d520c8c6870dd61a241284187840245a20bdd16f040244fa0b8c3bf116505be2ec8e5882af055c62241638016316a0abc00b0bf2316a0aacf771eb5054e028821d1999047608e82508193155c064413d810e0aba099c639036904860aa8448822b0dc45d54021878e0082086c36d13dd03de1c4897a81bf0b8c61640d78c5218b436540d381ae0562067c999091a266a05fc361062a0cf43458361228102de1728c748143028405b82df05a626aa05bc9910592264a050c95d12b20b1c4af408d9f3e00c2023c047014101d65088a03140e0b2c50240678686031a02ec03d22d9011e02382cd211d011e4d082d9135500ae4d180df05960b744d04027804e29641708a7f059a2a0a013c34714fa2962005c00b0566009c04385a500ba00ac2a1861d1b3a061a015c02700ba021c7d0847b0b4a00ac023820502ae1b142e780670582019c13f83311bfe0c72033c31b06320a846ff402b801632dc015802700ba023408681d3010e3e840de82b7029a27d40998ddd1781017601380871f42017403382051556033a033c02700ba058c01380871f4201742a1861d0d12169475d802b040636bc80481150e46164c8e1825c80bb017404d802680bb002c02e802b021a074c01380871f4232dc0de817080bb009c0f08027010e080c80482631b5e3e840b78f410331002e013808703b6169403a8271016e019c0908221187e2dfc60e8ff3181a01740054067804e01d462b8067155602fa033c0b703b6009c043807504e230fc1ff802b1586315c1e18ff3181a3bd40698b7f00a242240af806714b630a401b8153177d034e0ed80b700562b0c013807518ae0f0c7f98c0d1dea074c60e8279037e06f415b8236816f009c043807504e23e8423c80b702f609b416840b7804e01d40468c57016e315c0138075010e02347d081bd0c1e31d415b8ddd029a2ee4099895c811b021c7d082710b4a080c8048d251d5a15247594075804e00ac0ed8075008e08140468c3d15862efc01b80d318ae36bc0c88fef0a1e30fc52a8c2881a72aac3058c42811b009c03a8aab040a021c7d0808d019f06440bd408d98ae009c03a8aab03c2074203ac027010e00ac0ed85a5011a30f45618c1d019e01d45bf80d3181a03dc61f819d04a211f47198215056e172414a82a50d66310a07bc051080625d426d910721220ebc7ca8c2881a7066c84380d280eb30f460e80870b4a09e414f846f00ba04f40ce847d1c66172415286290d6601d46218c2909c203da09ec29f00ba09e42378c3d183a169461f84db1ebe01d461480f7877e00e40d340cf83b602340158ac3004e315c1e180cf01a730f4101816f201230fc349847109b6441c3e887e91fee3e3a067c60f18190236013808d02de058c0678027011a05bc62b80f703a1033e62b8027011a05bc0e88027010e3e8423e819d0b4a1b8406985e300923ec42a482ab04850236013802b011a2b2c067813d02c606a455a40cf805602340ca8ab518ae2b2c01380cf03532b241018f8f201204bc34981bb1a0e1f9a0cac08d0056315c013829f019f183c55e408d804e021c7d0808d0a8605ec30e8163040636bc80480cf0b25058e0b1813d810e3e84031813c811b06540138099004e080c0464195804e065462b830b004e065462b80871f4211bc0d5830d035e136c30781a8835f183c60a41a998ea06a45dc41ab9bba009a0d4c141146106560438fa1040606c46d741918b4a021c128847d047d05ee2d285431d6505be2d2808704a20674101816e82e3) (q (ReplayFast.packedGroup 6 0x2c1df80a50f4a03f400380f50822055c62140fd8822002c0528211082209d40ab8b310d7204343358f3281bb089480d40a5813e104400580dd014a1044005815701fa046c01c83bf22de44fc0e481eb0e86364445984330eb213643da8f650205046e20083ff1ac1040e044915d0b8a3d3c1288541093a126c2c740fd8822002c01040dd813e0374208837d0016028206ec09f0822002c1b8815700421044005816116d22dbc8b7817b0b3e403c89f823f042607ac017409f88ee104400590a71c461094276914302d638fc25382251fbe08d200dc0110036316203fcb83013e01fc0068a5703fe37745e18c1f024e315204fc011001a01fc7f9904d029a27f42768433216a1ecc04f80dd171617bc5c440dd829a23f44fe8087050e0374132409f8072100c0f3407f80222cac1df804f0822360c005815c805f11d481d401b814e2caa006c00d0206054c208801100360034081811b005e03f43d2807f000e10443d28d291a46080c7c7812f013d01fe00383bf00fe080c7c7812f187e027e01c83bf09b63ca4287809e80ff001c03f8d2081fb006c006841122de0d9c141806302ca0044081802f06fa03f40818c58823700bc6ae800706e2046c68e8d1f1a3637747c781e108ea2fa409786251965046e8b783670506018c0b2802f06fa104462f80fd84064424050402f877e0df420890a71fda03f41ed844f002627247d9802e8207003400891bf077e104478e8f530b620ab207ecfed0026450c1128167028a0b540ce40bf87c6113c54e400d9706003405f8c53003637740088403077e2f0c2ce8114801b00345c1409f86e242443e887e908e63f447ee400d8022006c629800d237e00e41df8d570406377404f400da37e31640f0800d183d027e3f58f4317ed006e208801100362cac0058d82803703f404f80111656314c00d8102814b0df420880a0803706ec052801b000e0efc68b90a702f620cc54b8cc702b61d743aa87570e8a36243e89107024a32ea00dc0071876100420890a722de055c89f81eb02e2136426d801b18cd040e0818c52814b0df420880a48207001c68a83bf214e070418440fd98b600441df8b2b0bea013a04fc011014e027a06ec08704c216ac0a689fd09da23f4779828708c20612008c0111821029685380a080232b1c00881ba814709cc32d858e802300440528c2c808f365405140118022011c61691bf1bc62cea008c0dd000e333c0088f1d01ba001c66780dd1736011c0088b2b01ba337c208800b19ca08dc07e81f7080639643aa8d8d1c72057c67040fd82d2150c13b8d690806104400588131cb21d546c68cbd1c72084c0ad8e711d7216ac2308223159903760d78010814b029405fc4110177002c62c40a58c020372050c3e322de332484a828305023d82010c4f900370db403190a722de05943358f3a8023004461640198f36167c8ea4011837600640238c53237e00840528b2b18b2018c044916f201e20cc141801b0142084c0ad80bb0022046c081814f017e03f20a7c3e51c8a2fda081c0350822100407e810303aa12da08dccc91b920e3a008c2010d8a053c00840bb80c6022421f80bb08ce00c41c590948037012c2238ed1029204640d2801b1f61029601080a502a903f61d78035115e10540f587d10eae3b4c09781310b8241e456f40a5811211dc7b18fe50b4e11dc0318089201e20cc2ef83ad08c2131c13586bf094d008604483c70042069c66490951ec61504052808900423d8c1e38cc90a82151c84a81a708c616bc131811b09d60d645cc40a58b5e18bc5c3409f96b6104489440198376011c00c80a518a6027c62d40bf8206068a04fc477102a31646258a81002a391a00cc047003206d404f81db000e068468b409f800e345c10b81bf0bf22054003809e8033011c00c80a5970604b459540198032029405f80fd0237046c6ab40fd817e0554010837e817f08048b08fe5029e26e2052cd4304d208041028ba3017e029420a40bf8402104426c81ad06c21aec39d87370f4602fa052c1930442063a00ccc53003203f40aa8e93014908863e987510f9e363401a8b8482ab205463640fd84420f1c7838a810a4a03f4222843f093e129435686b904e62ed46f9823f045e104c0aa8253134908be09b8964844308140d18035020608bc0f58221115d08be35c81030b9a45cc7f284ad025e3b4c3ab87d1082a08861e18c568347095462b401996b2006413a8b5a83272ecc2fa8bb0831f2d8c2fa8b60820713640818d991fca2bea0aacecb0b2100666258a810a4a03f400c8445087e1ab40aa40fd87522a02052cbad17ea1d046a54047808e3042048c13908e60242023c047158d02462cf81f3056e0fa4701408d84720292023cc2d04be06ec046804704420f1c40a4047985a097c04681bb0122011a069c68d045d02460dd808d214e45bc14184830ba6403c06984670c6218bc4198307011202442d885af04a1034e031808901f9024624185d3214e45bc80780d31066056c141840108b203fc23383070c62063c0488d4b17ea136c20c40918906429c8b78063201e0a041418089082205ec7b18de10a5a33241ad83af071a20840d684fd082a21bc04887d0831f429c2e9806302ca45bc14184670c5e1bcc3188833060e03fc241900f050202242088b5902f63d8c6f0852d19920d6c1c68821035a) (ReplayFast.packedGroup 6 0x2f7c6708741005e001c0818b44817f001c0058e85005e001c00585a515d62f7c67080bf168a44ac8618e7702ca39cc0da84d919be36bc2e4847103d6068a05fc103000d00fe3aa87b1034a3962017c007004a00fc01c8051005e03845f880bf01e22fba070c02f000e040c58f402f800e00bc05f80e11a7e10e409f80f481c3038462940bf81fa001a017c03f000e002c739844f020600e45aa8b53005e11c405f8b490016169420e8e77225e13645ae8eaf03b2123c38589d280b3248c17b81eb0f6201646d7403f9786001c0058e85000e00fc07e811116022c0c070c47108723d2c070905e8223001c00585a52256430c73b8163036a0ebc6d781eb1faa248c68740fd9ce6002a01fc03f000e002c73980fd020704a408840fd801616945598b55005e2d4c89590c31cee0cac5ae8a51036a3cfa07ac21b2242038626c83af02cd001e616800718b1030e0db81311089001e00380219d0a046a003cbc318aa1034003814506e2314c2388021083502fe1da8125063d00861d780c2800f03f4086800706e207c40ce4007828a0384035802101ea14441e080070a5e02fa07ac40d024e11c41b882e301e90086206814501c200340cb803300d60ebc1da91df0042164c06084fd1a6a040c34a81c4832f0dc401984710187030c7a140e1958e30b40cb81b101c2360c5f38aa9179d038608d81b1032e360c0708d15191607ec0d58d1109ce344c8818511075e38ec7438d0e81c3360c0dd8d83038e03840e689f10eb21ed489b84e71cd2181c6aa41cd9922077c2738c9481c33a1c1d780e0838f360c7398aa906e232445368c93027e3e348158471038d06ee5548c968363046c0d881bb17ea430c5e7860317e506ee08d8197218606c473981bb1a86325c6a88d1507660cb20ddc11b036239cc0dd841b083a0ebc26c87ec8377430c64886031a8106c673981b12186282c20d841d075e136460f8bc31532316401f83850f6e36dc6298439092d06c65ac8dfd1cee2d5c2ff8b5c832f2b1c0c1d12b0235041e1b08147020d05462d285250203292c08080c68253002c04d8e731cee3a1404385a50239044600585a5010e09447428e7702e239cc0b185c90af606c206bc2fd16323f5a012ce85001500560b1800b09ee035c1ef812903623e84012801d002a06ec07541058b4a04146d785c9049e065c7eb410582c6035c1ef800b09f607347988dde8197002c27d84f70b4a106c06b83df0222060c0658daf0b9208040828a1b02a203a2082ce11020a2e3c13140cb8016106c06b83df09f6073479880ca8223169408881190fb2179412d854b2091073600584f70b4a3f5c50685e3044e37042a48129099203a206bc00b09f613dc17780d6834f16942bf85850c3a36743ee85c881af16940d382471b5e080406b8f0f1466401a0d0d0fd1b8a426a020c0411f2606840be903e837b46540de8250838b113c0038aa4833b167410a819c824b10241b9873f0b2e0bda060c62b18c1027e0ad8124808b07e4892804505de027c06041c19bca3af20dfc147205d06a60f78e96834b0c9c0f581a482ab002c0b383c5000a05542d28ed1088e148469c84a70d7206a20ddc65b1fa614c4141863108ce41fa0dac5a5048d06be2d2808704a211dc0e7819b884e066a03ac075198506b614482508353292c0809006834f169412385c8833742a40cd8450834b143c6d741a38d2632120d0c3cd1e29067620684750bd23c92023c04921ea0282002c04b21e90006207821d13f607dc0028001008d027e1e28f23013e0e4a046c25704ba0ccc04641939ee209cc32e909a831f413c05741898296412a0c2c5ed19ed05ee2ab8e6b009d049609b812482e30fd4759416b850245c20b4c8390015059e20b800a82cb107400541638836002a0b0c59d0411057622289dc82af098c36341558a52112c76f410791420624083815b006a26520a9cac7185a25a4608414f938e009c661414d98a60516739811a800f001c51e412d800e34c2093c0071a6d046e0038c44821b001c6244103800e314207ec007178103de0038c4e8163001c56240af9f1e1074101817f04ba09c412c40a1860602bc0248f23013f3a740d44033800e34aa006cc8d000f001c11d80a0800f30440068007016100665f58c1e800f03f400380190065001e07e809f082200340fc8033000e03da019c41101ee002c0ae8c568033104400681f901ee2b8c60f800b17d6316a003cae3000e100c0058c3518520714019801881fb003407b841103d207e207bcc59001a10444de8b83001a06ec07b91cd203204b207bd17d165647340068041038a06ea07ac0c31db902963eb8cc2814310440fc409f8142003404f81bb2032315a050c1bb001a027c208800b0aae2a6a04fc007187603dc006406f80de254201bc1b7006d01fe11d82bb04163bd40e64037806e1d82010c5431e1641c4233400d958e00348c78ac7004217f4006402f963e10e45a940218822058a00dc1470232099c81c8a9301d1004610f9024801b3044006801b1fe60044006807f00364334010904d1cb6295c00981eb1d9e027c20887a51a96355c76a8cbf06e2167c017409f9cb6004c76791be80433fcc01090cd201e084c8268f1d14ae07ac62d85f9198631bc20083710b3200bc63340219e3a0df420890cd0042028200dc07f001a004400d809f0822))) (q (ReplayFast.packedGroup 6 0x120c22785b10aae14bc06f869b154e30b42d885eb08720092005c0030002012400a85570236120c6ee8a5f0142345c658840f03e9000e08d800b0022000c68a80bf1aad000e008800b0aae000c000811b0906377400b800da1fe003200bc0471a2d000e008800b0aae000408d809d000e00b468b8041015e2c240018c988023002c62c8095072e155c000811b18b600366ee8087025216940d78e7702021722005cc590bee174c2ab8001023602740c78c10800700045298439000500060008b2a800b11c41b885991f5e394a001cddd1795000608d80011d0a0012000c001017601e462d400182363d3461680011786000c00581cb013a155c02783af0236005c04185d30086044c6d0801d06a60232005c1831876015410e8d930eca1efc6fa8c568007002c1be8003002203dc634800c80233044017801100160df40018aa905de345a017cc6900150046005837d000600045fb8c69179d002e008800b005a02ec1e98e071a9a00540b18d4a805b001c673400b802207e4039800b0be233947038d4a801700040058ce117be13c486782ef23520ebc6678dad19c5004600084b10236004463f8bcf07a6447c1878e6f0a1e324423880451cea322c874802d00b601e464c802f192e3e248e98c950be6326a017c079193200045e78ed9102217b405e8c9b183e13ec71e81ec8023046c7a68010804b2fdc00a8bf48023001c106400b87a60202002cac7000a3f8c0054005909e00440628025185a00147f8802f02190096012801118590096005811b006a01442078001004a0ebc1e28c5718762ba43bf87c10ea61da40914025818a2f3401a8051004a314a008c01118a900be01a8f0300650046008800b18a6103c2cf802f1e6900460088e730219004600580b502be031400585d300221d8c0b7803f183e1ecc0f5840f014a13dc0648e4f013a029c083817b0075032627b8cb5086641e428780e2814b00340538121025900fe5f5800b958e316c01a8001000e00fc0648bf1001634fc68584730eaa058c0528007075e0f140928d108193029401a800101923c0c7398bee819300d40288025007e001c0058c52818b00045e1400b801613dc0aa40c39f22315a05fd0ff000d02f62cc81fd1b5102ee07b80a5802a02ea000c001023502160528cba80d3005462d403b8782354201bc4d9083d00660538ce08003000420d40119c72332c2078d4c8003006401b83d10022354400a80011aa500de01b8011000e33940008ce68033107401b8011075e006426c84f709f613c401d83c500d2350c68a8d4b027e40ac75a84710eaa14e40928d5680d3005462d85f318b900ee01d8ce919ca337c67086950fdd00de00883af00320df40018d8300d213dc01b808502da3e6c65440858186006201bcd8306fa000c01b8085079632646ab8aaf1a2d02161be80031aa500de03483af1b06103c01b8219010a0ebc6c183cb192e322c17581c308de472a034c3af1b063d2c1be80031a8a103c01b8219192100460088069012b001c62d406980220ebc1e283d100d230ec742801900d602f462d85a51ce639dc0e080ef0dde031c148813c80d300640348c3b081202c4115874d1b1a02546118c98812b169404a40b1836e3042034cd13192a354c2d28ef50129004600883c507a2006462b8f350eca1efc5748c3a806f00ec6bc89090ec61d5c3d98069204900461d780370aae00646168131002100de00c80b1017e338c01b8c7e817f05b46348c948163006404e8e77016205b402740b199c617cc67440198032046c56380b107a630b2058c41b023502068e980811f1217ec67440818bf617dc6aa40799e9a001a039cc7f1c0e324a00cc01900f2029c583801900e6103c0588e85160602041d7841f1d0e13640648b00810300640588e85160639dc7398b0b01022c0203cc07900322b5203ccc6900e50066039801900f102166a885f1192901e66348c10803301cc08d8085039603141d783cd00f22a5400c8e8506fa000c6298fd5017e07ac27d836d1e12062c6e840bf9e861ec43dd90c9017d031604281cb081e0df400191d31b063a14895841f1d0e075c26c80c51a923504064c471027e074464440c58ad602fc1d98245219102fe2f98d18810b046c042808323a60df4001841f218606046e7825b0192315a042c3af1b06006404289e9183d02160f991dc8033360c05e8085003101ce1be800318b5016603190a7201e20cc7af83071f99003e0f78035081611c47b590b7001e31e201fc01518b100960788c54802b001c08d8e771f2219bc62b4007985a000e00180250205000e00180590176001c1778103022244bc07e8015007a01cc06283c1007e363405f90891925031658180c5160101ce5828d4900e6350200ac0fd000e000c02c80bb020644bc08885a5083a032c26c814702fa00546d785c903d61a4c6dc8c52817f06dc839874f0eae1ecc05f40cb883a0414065411180b239cc05d410380b2316207ac60d16b901660818003023644bc3018c56800703f408d8059199e39cc7428cdf0006338202ccc3b022203f4554805901fa03d464b4111987603f4554810381fa029c60840fd800e3774595405980b20ebc0b140f59b063392017c769005d038622d81b30525000e09c805501e2000c0f140598b4a016205fc1a51b2100be1b88ee8800f001c01280bf005e) (q (ReplayFast.packedGroup 6 0x46c003825d0b8a170c73b802b107a00ec60040158002011408d816b000e39cc0328e77083610740b48003011601dc03190ff225e45bc85d900f10660164141804102ee09441d685a701fe37bc23380310c560134298866d003603a47bf826e800f046c0008c59002e001c0b5802b0006029c762811917be000462c8017002a11d400181310032403c419821302b6167404640198002316400b805b0006029c00a813100ee2b1c01a90db00321d540248cd28033316400b8003014e005400c840b0b32014c667401980021664001813108ea403c04c8832800f005c62c8003014e00840038ce0802b008400c8002800f0004003816b0056316400180a7002e3b1403b8ac7006a00540e4913f1ce607ac52680930eaa0124667800100ee2b1c1e5805500dd01261b9840523050056000800718b2000c053801700ee2b1c01a808b002a13dc74383eb07be03b480789f70426014200ac41d0002316400180a7002e016c010808b09f6005485d804900e601a467e40498006022c2f6804e802b316400180a7000e005c526852f01be259a003c00102d600ac62c802100b6000c05380171d8a01dc56380350116026c04b8007012a1f8457383df0126474c3ad80491b6e005403c8081021201a204ac0011ce6005c015816b0006022c04a913e813700048b78097000200ac8b7900f0426316400180a7002e022c409816b00ee2b1c01a8007010b2b9c028c09300a21d5203cc0030116021403c4055800242ec6dd4051a382307a024c18500a1005e00080450056008402a816b1b8200b476283671cee3e447478e7300b6064400b801f0172372c04d8edf0896036c06c8157056a0c5c024409b800237ac28184810049005e0228001004239cc0b58055005637040168ec506ce0a0c73b8f911d1e012c02d819118b2000c04581bf0d9a07dc10789cd1986005c12e40559ce639dc87f8f9100423164001808b019a026c04e8055013e17ac6a040559f2243fc73b805b1a26015468c409f800211c42cc8077158e43e452e87e70fae355204ec00100ee2b1c6888d491eea34fa04dce771f22016c6a980551ab50266109815b0119025e27b8149207102360008077158e000c01a81f721b61d743aa87451b123ef2029c0010166000c098847500ee2b1c0298373006a329c3e687550f021d1c7938fda80a3000c0538cf4802b33cc67c8cfd0fae33aa001c00102362cac00180150839000e0018c58808301141a6854f00820222001c11b00b6000c028808d0236000c0288f9116ad02362f58b5a80a300047c8802b02d637740c48e771dee02640d08193011a0934127841d02fa0142046c001015a05cc20e4051856a3b12001c02b000500be1b38ec4805703740004003823639cc2d8805b0042106c046828306ce00bc6b4800304b637740c4808900560a9c051402b808a046c739841d09f616c420d808d050600bc001818900a2330c3668367005a00aa028c0450b62046c20e84fb1ce6106c0468283005e000c0c486cd00420d9c016803b1eb200ac60f402f8002016c010807722f60f7c6e580590112014401240038002046c739808d06ce107427d85b100b60084378816b227e2d7401780030c5618c406085af004a289404b402f808a00047398dd304c6025a001c0450002107427d8e7300421204012802f0006113404bca9102560256003820e811b0664000405b800208b47a98021083a39dc02d408980023bac28380879ebe0092041cbd71f222f72040c00100ee2b1c04080a716c61e0c5a540818bd633ba03cccad014e2d02039ccf1014e2d92037c96100de255a034c00100ee2b1c6a7847100d2029c5a7878316dd01a666a8a5d1a05016e000816b1e3a08a405690f70aa218b42d5912680ab17fc2f98d5680a300040318b970759013e5ad80a719cd0126126814e808f2f0c000841b075e05ac7ea81eb22d1001612e800502160c4a002c005183d007600081f3003901160448000808309f42e4403f879a2b1a01bc3af006d00ee4e38879018d00ce76d822d0156001a017c627047900b606982c0804f07bc0ca40258112094200ec03d012607543ae875504261d146c4809f01590046008811e802f0aa41a88026800f0d7c0a38dc1000e13ec0c6400786be051c6e08267031a03a40038dd31b96280442a40159f1e3ecc0b98efa8023046c0438049012e026400a909b1bba005c11982c3032606f4008841c802f1714252819b1ec500566ee82330586064c0438099083a012404b85c7037a00460bf802a801b0d04063400b84c62802000c0011705001e00f801301c9001625f82e4800300040a6400382ae098c11e40018006001c0028c590002046c6ee912f01363a1410e800b19622f6465d81351c2d002e10e813b1786315470b8c3a8007000c62b40078002046c0028003001635446a9800d000d002e08d8c5b1f22001a002c0690be216642078001023637740018011183e1a6c62b8bc3225e050461d8e8506e631542388005092a30b4219800a80230624608400b87a2279a001c0030016102400885eb000200540168175048500460008ddd072e00542d883b30bd600940088f9302960c92008c5b100023774012843909060df422785110aae0f7c2978a9c8017000c00a800b002217ac68b40118002046c0208153023600046ee85b10906062460f8e770d9a) (ReplayFast.packedGroup 6 0x51408d8045000246e4002844f003e008462c8c5318aa2f0c2388e8b09ba000c00d8007001207640688232800f006c2ab80250782004c00a8a428007005c0ad903c800300440008e7718ba3774001860d0011000e007803f1cee0084005801b000e010c023800f009200ac0198e43001a000c017802d0c3900066ee8b2b007a007c01080051a9600646a18139003a009c65f80011aad007e2d8801f002207ec014815b002e008c00d80311ef6181c1d791d31b3500c6014815b002e004400d8e0d0eaa1eec01181fb0042315461d83b5011e10148148ca701c242ca014cc53002207ec01e80290f8e024c3aa8d891e262f0a014cc53027200440fd803d01261d643da80291b7a00c47bd8607075e107c27d8c57225e366a018c03d18a600440fd80930eaa0dc417185b10042001462a90e718b644bc0008c3b183e10140dc4029800a003c1d7804901be043a00fc0371655003e02180470081002659580110042003c62d8021165639dc00581d918ae44bc20d803b083a3f5c0d3861d042614dc2c1857b006236bc3c280d703d636443ac87510eaa1eec3ae87451ef61d0c322828d003e275c4f2898d0846199c004882300da03cc3b6839f08bd007e00881eb1b221d643a8875d0e8a1e4c7bd8743006a092401489bf06be007a01ac22b04961c1c68c4029884619140088249001200a41978329135605e44b94009807201c400480348053004407983050266269c01489c2801f39dc2fd8e731a9e003c6a34037806e01160028c2c806f316401b912f008a315a01bc0370042315201bcc590b3a39cc61d840518a643e43f38ddd0b3a2f0c08a8037234500d60b081e4805b46c42ef8f0f01f2271c01686310069001e00d8006802b01ac00a404180822b1a019c033158d01261eb8ac6808f045c563404380862b1a00dc01b158d0006000811a808b180c0084041803601f2019c01b00f5007609b801c800300cc000403b80be000201ac0450359000e0018f8680633b6c000402f80063a22016c04504f900ae6938000805343b40004025a2f60002011c8330001007e00182068037015c00040198006305a00bc0a90001001e6e58000800b001c0024013800602c2002c41b00063d345638005166e0f4462b8f4d158e001473b80f4800b030c00981a90006004c1cb8035000a3264058877e800b01140018021000a39dc0a88c9b0bfe325a009d0ff187500167c8841d09f600040018019223e074c00290ff002e107462b8a1d03421e8c87e8dd70cda21841ca8627002602a46e5817310aa0af410380b6803300040018c57223e2b1c77a81d3000a43fc00b841d143a00646938dcb04620a0427d867480330004001800521fe005c50e841d002601841ca8de70f3e09fc1188980802f00048d8855300c2372a008c003182100360008061033e372a005c0450002019c00680ac800b001420e400780060042002c0030022011400080030016008488f817f045a39dc0b98f91018e02a4009839521fa001400389c7193601fc563400b89f6002a00ac00303a5002e010800b071e200476f839507a2004c27b8001008a000c69380c7002a3c3c2d2820b057603344ac4015800216ac043400b808a0004010800b0c5a16b40ae80250a6a05c4344804b141a200c87f855080170114000800b000a001c01084f7045a3e4487e80c70006082c15d8959019e0352005c04500423b44221844b090200a2003c045001500160228001004209e42d28427093206b42e4400380420054003811b1cee053400180050262106c1d7841d09b2005c2398d19206a333c7c885f31a25005e00384070b3e0084002805318a9001e000800702d2316a002c021000205ac003802b000a061c08d80051f2239cc00b801900362ef408d802b008e000a00dc00301160e8c5f0801d17b50066000811b000e39cc20d816906ce072412d8089042644fc0f580151cee00ac0b58dc10032314c08d8f910006006c00f8143183d007e08d841b075e000c087805d0a1e10cc8f0858e803700040018077158e00d404240198002046c0038e73083605a41b381c904b6022489f81eb1f2239dc01583af083a000c09781730152007c00980190046163c28785c7021e00ec6a78cd51a06330c678840501210066000811b1f22106c1d7841d09b201dc5638003006a03ac219805d0482337a00bcf3300010016000802b02d600bc000802b02d63b140228001002a046c0b5800700ee106c1ef802b005a39dc00b904908ae0a8c00282010626051c5e14005800e00642d385a9000a3fd400d4005808a046c015802d1cee39cc001808b02b200c43f2800480330004022811b1cee39cc0128f5f0032006c08e8031808a046c739800301160e8c0ac802b005a39dc01d80748037000408d841d009603a40758173229d006600080450236001c012841b083a00c40cd40178002011400a8077000e046c20d83df06fa05ac0b485531cee39cc20e825b0eee084c00b80251d5e3d7c00d80190063289c07d8ff48037000408d8077158e000c01a808b02b20e8c49081d50105006600080070236096c109877704ba01dc20d83df1cee00ac76f85c70076330c0008077158e000c01a81d4802f000408d800704ba005403b841b07be169c2d485c303ba0114003811b005600b473b8e730006022c0ac83a3002e3d640738c1e802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24718 : (runProg 6 (evenMask 217) (s24718,get4 s24718 0) p24718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h80 h82 h85 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s24718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1136,Z5091,Z1136,Z1136⟩,⟨(R u37 Z1961 37),Z7289,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2871 56)⟩,⟨⟨Z191,(R (R Z4046 u8 8) u72 72),Z191,Z191⟩,⟨(R u91 Z1380 91),Z5611,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2325 u77 77),Z7646,(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z555 91),Z4478,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1537,(R (R Z6863 u44 44) u108 108),Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z7767,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩,⟨⟨(R u80 Z822 80),(R (R Z4785 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1733 u38 38),(R (R Z7087 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2682,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,Z5172,Z1180,Z1180⟩,⟨Z2064,(R (R Z7516 u18 18) u82 82),Z2064,Z2064⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4150,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1421 91),Z5776,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z7676,Z2368,Z2368⟩,Z3181⟩,⟨⟨(R u13 Z621 13),Z4568,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u27 Z1558 27),Z6911,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z7788,Z2573,Z2573⟩,Z3293⟩,⟨⟨(R u91 Z970 91),(R (R Z4826 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z7136,Z1799,Z1799⟩,(R u37 (R u21 Z2719 21) 37),Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1208 56),Z5367,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2150,(R (R Z7535 u18 18) u82 82),Z2150,Z2150⟩,(R u57 Z2952 57)⟩,⟨⟨Z463,Z4272,Z463,Z463⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z6796 u18 18) u82 82),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2406,(R (R Z7716 u44 44) u108 108),Z2406,Z2406⟩,Z3202⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨(R u91 Z1597 91),Z6986,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R (R Z7819 u44 44) u108 108),Z2623,Z2623⟩,Z3321⟩,⟨⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1834,(R (R Z7207 u18 18) u82 82),Z1834,Z1834⟩,Z2784,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4006 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5462,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2207,(R (R Z7555 u18 18) u82 82),Z2207,Z2207⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z501,Z4368,Z501,Z501⟩,⟨Z1515,Z6833,Z1515,Z1515⟩,⟨Z2449,(R (R Z7749 u44 44) u108 108),Z2449,Z2449⟩,Z3245⟩,⟨⟨(R u80 Z755 80),(R (R Z4758 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1646 80),Z7023,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u56 Z2653 56),Z7848,(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3382⟩,⟨⟨(R u21 Z1060 21),(R (R Z4891 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R Z1869 u108 108),Z7251,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2850,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5127,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z7501 u18 18) u82 82),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 Z2875 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4060,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1390 91),Z5677,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z7651,Z2342,Z2342⟩,(R u121 Z3143 121)⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨Z1541,(R (R Z6867 u44 44) u108 108),Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z7772,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3274⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4793 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1752,(R (R Z7092 u18 18) u82 82),Z1752,Z1752⟩,Z2689,Z3512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z5178,Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R (R Z7522 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4180,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1425 91),Z5816,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u102 102),Z7685,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3187⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4604,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u27 Z1566 27),(R (R Z6949 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,Z7794,Z2584,Z2584⟩,Z3300⟩,⟨⟨(R u91 Z979 91),(R (R Z4836 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1814 u103 103),(R (R Z7153 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u101 Z2734 101),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3976 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1219 56),Z5379,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2162,(R (R Z7541 u18 18) u82 82),Z2162,Z2162⟩,(R u57 Z2956 57)⟩,⟨⟨Z475,Z4304,Z475,Z475⟩,⟨Z1503,(R (R Z6800 u18 18) u82 82),Z1503,Z1503⟩,⟨Z2418,Z7723,Z2418,Z2418⟩,Z3206⟩,⟨⟨(R u80 Z710 80),Z4708,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1621,(R (R Z7002 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2632,(R (R Z7823 u44 44) u108 108),Z2632,Z2632⟩,Z3337⟩,⟨⟨Z1033,(R (R Z4859 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1848,(R (R Z7212 u18 18) u82 82),Z1848,Z1848⟩,(R (R Z2800 u102 102) u120 120),Z3666⟩⟩,⟨⟨⟨Z139,(R (R Z4016 u8 8) u72 72),Z139,Z139⟩,⟨Z1346,Z5491,Z1346,Z1346⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7561 u18 18) u82 82),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3089⟩,⟨⟨Z508,Z4412,Z508,Z508⟩,⟨Z1519,Z6840,Z1519,Z1519⟩,⟨Z2463,(R (R Z7753 u44 44) u108 108),Z2463,Z2463⟩,Z3257⟩,⟨⟨(R u80 Z760 80),(R (R Z4765 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1650,Z7030,Z1650,Z1650⟩,(R u56 Z2658 56),Z3390⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5015,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z7259,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2857 u103 103) u120 120),Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1147 u82 82),Z5136,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2011,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z2011,Z2011⟩,(R u56 Z2879 56)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4104,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),Z5723,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R (R Z7667 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨(R u80 Z592 80),Z4524,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1546,Z6881,Z1546,Z1546⟩,⟨Z2553,(R (R Z7777 u44 44) u108 108),Z2553,Z2553⟩,(R u56 Z3278 56)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1760 u102 102),Z7108,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2696 u120 120),Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u85 85),Z5190,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,(R (R Z7526 u18 18) u82 82),Z2112,Z2112⟩,(R u121 Z2942 121)⟩,⟨⟨Z406,Z4204,Z406,Z406⟩,⟨(R u91 Z1429 91),Z5856,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,(R (R Z7698 u44 44) u108 108),Z2382,Z2382⟩,Z3194⟩,⟨⟨(R u13 Z676 13),Z4632,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1580 91),(R (R Z6958 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u82 82),(R (R Z7800 u44 44) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3309⟩,⟨⟨Z989,(R (R Z4842 u8 8) u72 72),Z989,Z989⟩,⟨Z1819,Z7159,Z1819,Z1819⟩,Z2753,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3984 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨(R Z2166 u108 108),(R (R Z7545 u18 18) u82 82),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z482,Z4320,Z482,Z482⟩,⟨Z1507,(R (R Z6804 u18 18) u82 82),Z1507,Z1507⟩,⟨(R Z2430 u103 103),Z7737,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3210⟩,⟨⟨Z714,(R (R Z4733 u8 8) u72 72),Z714,Z714⟩,⟨(R Z1632 u16 16),(R (R Z7009 u44 44) u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2644 u123 123),(R (R Z7827 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3353⟩,⟨⟨(R Z1037 u82 82),(R (R Z4869 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1856,Z7232,Z1856,Z1856⟩,(R (R Z2805 u102 102) u120 120),Z3690⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4024 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5500,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z7566 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u27 Z518 27),Z4432,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1527,(R (R Z6849 u44 44) u108 108),Z1527,Z1527⟩,⟨(R u80 Z2470 80),Z7758,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u80 Z806 80),(R (R Z4769 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7039 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2662,Z3433⟩,⟨⟨(R u21 Z1099 21),Z5071,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R (R Z7273 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2863 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z5159,Z1158,Z1158⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7510 u18 18) u82 82),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u56 Z2885 56)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4132,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u27 Z1401 27),Z5750,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,(R (R Z7671 u44 44) u108 108),Z2356,Z2356⟩,Z3174⟩,⟨⟨(R u80 Z603 80),Z4544,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1550,Z6905,Z1550,Z1550⟩,⟨(R Z2564 u18 18),(R (R Z7781 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z4810 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1786,Z7126,Z1786,Z1786⟩,(R u37 Z2703 37),Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1200 u85 85),Z5282,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,(R (R Z7531 u18 18) u82 82),Z2135,Z2135⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z6752,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨Z2392,(R (R Z7712 u44 44) u108 108),Z2392,Z2392⟩,Z3198⟩,⟨⟨(R u13 Z680 13),Z4668,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u91 Z1590 91),Z6976,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,Z7810,Z2600,Z2600⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z1011 u18 18),(R (R Z4847 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1825,(R (R Z7203 u18 18) u82 82),Z1825,Z1825⟩,(R u56 Z2764 56),Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5441,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2170,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z2170,Z2170⟩,(R u121 Z2980 121)⟩,⟨⟨Z492,Z4348,Z492,Z492⟩,⟨Z1511,Z6824,Z1511,Z1511⟩,⟨Z2435,Z7744,Z2435,Z2435⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z722 u77 77),(R (R Z4753 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1641,(R (R Z7019 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u56 Z2648 56),(R (R Z7831 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3375⟩,⟨⟨(R u21 Z1043 21),(R (R Z4884 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1865 u108 108),(R (R Z7241 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2815 56),Z3708⟩⟩,⟨⟨⟨Z187,(R (R Z4038 u8 8) u72 72),Z187,Z187⟩,⟨(R u27 Z1371 27),Z5545,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),Z7638,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z546 91),Z4460,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1533,Z6855,Z1533,Z1533⟩,⟨(R u80 Z2477 80),Z7763,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u80 Z813 80),(R (R Z4781 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7083 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2675,Z3443⟩,⟨⟨Z1109,Z5085,Z1109,Z1109⟩,⟨(R u101 Z1903 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u56 Z2867 56),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,Z5115,Z1137,Z1137⟩,⟨(R u37 Z1962 37),Z7290,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2872 56)⟩,⟨⟨(R Z192 u72 72),(R (R Z4048 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1381 91),Z5661,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z7648,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1538,(R (R Z6864 u44 44) u108 108),Z1538,Z1538⟩,⟨(R u121 Z2519 121),Z7768,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3271⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4787 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1734 u38 38),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2683,Z3508⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z5175,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R Z7518 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4156,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z5780,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z7680,Z2371,Z2371⟩,Z3182⟩,⟨⟨(R u13 Z622 13),Z4572,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u27 Z1559 27),Z6916,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,Z7789,Z2578,Z2578⟩,Z3294⟩,⟨⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1801,(R (R Z7145 u44 44) u108 108),Z1801,Z1801⟩,(R u37 (R u21 Z2720 21) 37),Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1210 56),Z5373,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2152,(R (R Z7538 u18 18) u82 82),Z2152,Z2152⟩,(R u57 Z2953 57)⟩,⟨⟨Z466,Z4280,Z466,Z466⟩,⟨Z1500,(R (R Z6797 u18 18) u82 82),Z1500,Z1500⟩,⟨Z2409,(R (R Z7717 u44 44) u108 108),Z2409,Z2409⟩,Z3203⟩,⟨⟨Z691,Z4692,Z691,Z691⟩,⟨(R u91 Z1598 91),Z6988,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,(R (R Z7820 u44 44) u108 108),Z2626,Z2626⟩,Z3322⟩,⟨⟨Z1022,(R (R Z4856 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1837,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z1837,Z1837⟩,Z2786,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4008 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u25 25),Z5463,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2214,(R (R Z7556 u18 18) u82 82),Z2214,Z2214⟩,(R Z3074 u59 59)⟩,⟨⟨Z504,Z4372,Z504,Z504⟩,⟨Z1516,Z6835,Z1516,Z1516⟩,⟨(R Z2456 u44 44),(R (R Z7750 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3246⟩,⟨⟨(R u80 Z757 80),(R (R Z4759 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1647,Z7025,Z1647,Z1647⟩,⟨(R u56 Z2654 56),Z7849,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3384⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4895 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1870 u108 108),Z7254,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2853 u103 103) u120 120),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5131,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z7502 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2876 56)⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5693,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2345,(R (R Z7653 u44 44) u108 108),Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z579,Z4512,Z579,Z579⟩,⟨Z1543,(R (R Z6868 u44 44) u108 108),Z1543,Z1543⟩,⟨(R u121 Z2532 121),Z7773,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4796 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1753,(R (R Z7093 u18 18) u82 82),Z1753,Z1753⟩,Z2693,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5180,Z1193,Z1193⟩,⟨(R u121 Z2102 121),(R (R Z7523 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4184,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1426 91),Z5851,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2379 u102 102),(R (R Z7690 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3188⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4612,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2588,(R (R Z7797 u44 44) u108 108),Z2588,Z2588⟩,Z3302⟩,⟨⟨(R u91 Z980 91),(R (R Z4838 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,(R (R Z7154 u44 44) u108 108),Z1815,Z1815⟩,(R u101 Z2738 101),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1222 u8 8),Z5403,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2163,(R (R Z7542 u18 18) u82 82),Z2163,Z2163⟩,(R u121 Z2973 121)⟩,⟨⟨Z478,Z4308,Z478,Z478⟩,⟨Z1504,(R (R Z6801 u18 18) u82 82),Z1504,Z1504⟩,⟨Z2420,Z7727,Z2420,Z2420⟩,Z3207⟩,⟨⟨(R u80 Z711 80),Z4724,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1628,Z7003,Z1628,Z1628⟩,⟨Z2639,(R (R Z7824 u44 44) u108 108),Z2639,Z2639⟩,Z3339⟩,⟨⟨Z1034,(R (R Z4862 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1850,(R (R Z7213 u18 18) u82 82),Z1850,Z1850⟩,(R (R Z2802 u102 102) u120 120),Z3668⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1354 u82 82) u89 89),Z5493,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7562 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3096⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨Z1520,(R (R Z6841 u44 44) u108 108),Z1520,Z1520⟩,⟨Z2464,Z7755,Z2464,Z2464⟩,(R Z3258 u123 123)⟩,⟨⟨Z768,(R (R Z4766 u8 8) u72 72),Z768,Z768⟩,⟨(R u80 Z1651 80),Z7031,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2659 56),Z3415⟩,⟨⟨Z1095,Z5065,Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R (R Z7265 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u56 Z2860 56),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5137,Z1148,Z1148⟩,⟨(R u56 Z2028 56),(R (R Z7506 u18 18) u82 82),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u56 Z2880 56)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4112,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1397 27),Z5724,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),(R (R Z7668 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨Z1547,Z6889,Z1547,Z1547⟩,⟨Z2558,(R (R Z7778 u44 44) u108 108),Z2558,Z2558⟩,(R u56 Z3279 56)⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4802 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R Z1761 u102 102),(R (R Z7121 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2698 u120 120),Z3550⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z1197 u85 85),Z5191,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2117,(R (R Z7528 u18 18) u82 82),Z2117,Z2117⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4210,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u91 Z1430 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2386,Z7699,Z2386,Z2386⟩,Z3195⟩,⟨⟨(R u13 Z677 13),Z4648,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1584 91),Z6971,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u82 82),(R (R Z7801 u44 44) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩,(R Z3311 u120 120)⟩,⟨⟨Z995,(R (R Z4843 u8 8) u72 72),Z995,Z995⟩,⟨Z1821,Z7161,Z1821,Z1821⟩,(R u56 Z2754 56),Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3988 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1238,Z5411,Z1238,Z1238⟩,⟨(R Z2167 u108 108),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z484,Z4324,Z484,Z484⟩,⟨Z1508,(R (R Z6805 u18 18) u82 82),Z1508,Z1508⟩,⟨(R Z2432 u103 103),Z7739,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3211⟩,⟨⟨Z715,(R (R Z4744 u8 8) u72 72),Z715,Z715⟩,⟨Z1634,(R (R Z7016 u44 44) u108 108),Z1634,Z1634⟩,⟨(R Z2645 u123 123),(R (R Z7828 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3359⟩,⟨⟨(R Z1038 u82 82),(R (R Z4873 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1857,Z7235,Z1857,Z1857⟩,Z2806,Z3691⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4028 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5506,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u37 (R u13 Z2285 13) 37),Z7633,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u27 Z522 27),Z4444,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1528,Z6850,Z1528,Z1528⟩,⟨(R u80 Z2471 80),Z7759,(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u80 Z807 80),(R (R Z4772 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7041,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2664 56),Z3437⟩,⟨⟨(R u21 Z1103 21),Z5072,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1899 101),(R (R Z7274 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 Z2864 56),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1160 21),Z5162,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7512 u18 18) u82 82),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4140,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u27 Z1402 27),Z5751,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,(R (R Z7672 u44 44) u108 108),Z2358,Z2358⟩,Z3178⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨Z1551,Z6906,Z1551,Z1551⟩,⟨(R Z2567 u18 18),Z7782,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3283⟩,⟨⟨(R u27 Z954 27),(R (R Z4811 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1787,(R (R Z7130 u44 44) u108 108),Z1787,Z1787⟩,(R u37 Z2708 37),Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z5353,Z1201,Z1201⟩,⟨Z2137,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z2137,Z2137⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4252,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6757 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2401,(R (R Z7713 u44 44) u108 108),Z2401,Z2401⟩,Z3199⟩,⟨⟨(R u13 Z681 13),Z4672,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u91 Z1591 91),Z6977,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2616 u59 59),Z7812,(R Z2616 u59 59),(R Z2616 u59 59)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z1012 u18 18),(R (R Z4848 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1828,(R (R Z7204 u18 18) u82 82),Z1828,Z1828⟩,(R u56 Z2766 56),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4000 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5443,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2181,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z2181,Z2181⟩,(R u121 Z2981 121)⟩,⟨⟨Z495,Z4352,Z495,Z495⟩,⟨Z1512,Z6826,Z1512,Z1512⟩,⟨Z2437,Z7745,Z2437,Z2437⟩,Z3239⟩,⟨⟨Z724,(R (R Z4755 u8 8) u72 72),Z724,Z724⟩,⟨(R u80 Z1642 80),(R (R Z7020 u44 44) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2649,(R (R Z7832 u44 44) u108 108),Z2649,Z2649⟩,Z3376⟩,⟨⟨(R u21 Z1047 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R Z1866 u108 108),Z7242,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2819,Z3716⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4040 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1374 27),Z5587,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),Z7643,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z4468,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1534,(R (R Z6856 u44 44) u108 108),Z1534,Z1534⟩,⟨(R u80 Z2481 80),Z7764,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3267⟩,⟨⟨(R u80 Z815 80),(R (R Z4782 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7084 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2676,Z3445⟩,⟨⟨Z1111,Z5086,Z1111,Z1111⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7282,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u56 Z2868 56),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z7291,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2873 56)⟩,⟨⟨(R Z193 u72 72),Z4052,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1387 91),Z5674,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,Z7649,Z2330,Z2330⟩,(R u121 Z3138 121)⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨Z1539,(R (R Z6865 u44 44) u108 108),Z1539,Z1539⟩,⟨(R u121 Z2523 121),(R (R Z7769 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4788 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R Z1735 u38 38),(R (R Z7089 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2687,Z3509⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z5176,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z7519 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4160,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z5800,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z7682,Z2374,Z2374⟩,Z3184⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4584,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1560 27),(R (R Z6947 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2579,Z7791,Z2579,Z2579⟩,Z3296⟩,⟨⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1812 u103 103),Z7146,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u101 Z2729 101),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3895 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1214 56),Z5376,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2160,(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),Z2160,Z2160⟩,(R u57 Z2954 57)⟩,⟨⟨Z471,Z4292,Z471,Z471⟩,⟨Z1501,(R (R Z6798 u18 18) u82 82),Z1501,Z1501⟩,⟨Z2414,Z7719,Z2414,Z2414⟩,Z3204⟩,⟨⟨(R u80 Z708 80),Z4700,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1603,(R (R Z6994 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2627,(R (R Z7821 u44 44) u108 108),Z2627,Z2627⟩,Z3326⟩,⟨⟨Z1025,(R (R Z4857 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1845,(R (R Z7209 u18 18) u82 82),Z1845,Z1845⟩,Z2788,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4010 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5467,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7558 u18 18) u82 82),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z506,Z4380,Z506,Z506⟩,⟨Z1517,Z6837,Z1517,Z1517⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7751 u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3247⟩,⟨⟨(R u80 Z758 80),(R (R Z4761 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1648 80),Z7026,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2655,Z3385⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z7255,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2855 u103 103) u120 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1145 u85 85),Z5132,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z7503 u18 18) u82 82),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2877 56)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4080,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨Z2348,(R (R Z7660 u44 44) u108 108),Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4516,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1544,Z6871,Z1544,Z1544⟩,⟨Z2537,Z7774,Z2537,Z2537⟩,Z3276⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4798 u8 8) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1754,(R (R Z7094 u18 18) u82 82),Z1754,Z1754⟩,(R Z2694 u120 120),Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z5182,Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4196,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2380 u102 102),Z7691,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3192⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4616,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u27 Z1571 27),(R (R Z6953 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u82 82),(R (R Z7798 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3303⟩,⟨⟨(R u91 Z982 91),(R (R Z4839 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1817 u103 103),(R (R Z7155 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u101 Z2740 101),Z3619⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3980 u8 8) u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1228,Z5405,Z1228,Z1228⟩,⟨(R Z2164 u108 108),(R (R Z7543 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z480,Z4312,Z480,Z480⟩,⟨Z1505,(R (R Z6802 u18 18) u82 82),Z1505,Z1505⟩,⟨Z2421,Z7733,Z2421,Z2421⟩,Z3208⟩,⟨⟨(R u80 Z712 80),Z4728,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1630 u16 16),Z7007,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2641 u123 123),(R (R Z7825 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3351⟩,⟨⟨Z1035,(R (R Z4863 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1851,Z7227,Z1851,Z1851⟩,(R (R Z2803 u102 102) u120 120),Z3670⟩⟩,⟨⟨⟨Z149,(R (R Z4022 u8 8) u72 72),Z149,Z149⟩,⟨(R (R Z1355 u82 82) u89 89),Z5494,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2222 u123 123),(R (R Z7564 u18 18) u82 82),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z510,Z4424,Z510,Z510⟩,⟨Z1524,Z6844,Z1524,Z1524⟩,⟨(R u80 Z2465 80),Z7756,(R u80 Z2465 80),(R u80 Z2465 80)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z776 u77 77),(R (R Z4767 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u80 Z1652 80),Z7032,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u56 Z2660 56),Z3417⟩,⟨⟨(R u21 Z1097 21),Z5066,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1885 37),Z7266,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2861 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1151 21),Z5146,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7507 u18 18) u82 82),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u56 Z2881 56)⟩,⟨⟨(R Z294 u72 72),Z4120,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1398 27),Z5735,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),(R (R Z7669 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3172⟩,⟨⟨(R u80 Z596 80),Z4532,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1548,(R (R Z6894 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2562,(R (R Z7779 u44 44) u108 108),Z2562,Z2562⟩,Z3280⟩,⟨⟨Z936,(R (R Z4803 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1763 u102 102),Z7122,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2699 u120 120),Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u85 85),Z5192,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2122,(R (R Z7529 u18 18) u82 82),Z2122,Z2122⟩,Z2946⟩,⟨⟨(R u1 Z415 1),Z4220,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1446,(R (R Z6734 u18 18) u82 82),Z1446,Z1446⟩,⟨Z2388,Z7700,Z2388,Z2388⟩,Z3196⟩,⟨⟨(R u13 Z678 13),Z4652,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u91 Z1585 91),Z6972,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u82 82),(R (R Z7802 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R Z3312 u120 120)⟩,⟨⟨Z1006,(R (R Z4844 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1822,Z7165,Z1822,Z1822⟩,(R u56 Z2755 56),Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3990 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1249 u120 120),Z5431,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2168,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z2168,Z2168⟩,(R u121 Z2978 121)⟩,⟨⟨Z488,Z4328,Z488,Z488⟩,⟨Z1509,(R (R Z6822 u44 44) u108 108),Z1509,Z1509⟩,⟨(R Z2433 u103 103),Z7740,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3233 u59 59)⟩,⟨⟨Z716,(R (R Z4751 u8 8) u72 72),Z716,Z716⟩,⟨(R u80 Z1635 80),(R (R Z7017 u44 44) u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2646 u123 123),(R (R Z7829 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3372⟩,⟨⟨(R Z1039 u82 82),(R (R Z4874 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1860,Z7236,Z1860,Z1860⟩,(R u56 Z2811 56),Z3692⟩⟩,⟨⟨⟨Z175,(R (R Z4030 u8 8) u72 72),Z175,Z175⟩,⟨(R u27 Z1363 27),Z5507,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R (R Z7636 u44 44) u108 108),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u27 Z531 27),Z4448,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,Z6851,Z1530,Z1530⟩,⟨Z2475,Z7761,Z2475,Z2475⟩,Z3264⟩,⟨⟨(R u80 Z809 80),(R (R Z4775 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7046 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 Z2665 56),Z3439⟩,⟨⟨(R u21 Z1104 21),Z5076,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u56 Z2865 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),Z5165,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7513 u18 18) u82 82),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u57 Z2916 57)⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,⟨(R u27 Z1403 27),Z5755,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,Z7674,Z2365,Z2365⟩,Z3179⟩,⟨⟨(R u80 Z608 80),Z4552,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1552,Z6907,Z1552,Z1552⟩,⟨Z2568,Z7784,Z2568,Z2568⟩,(R u56 Z3284 56)⟩,⟨⟨(R u91 Z964 91),(R (R Z4812 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1788,Z7133,Z1788,Z1788⟩,(R u37 (R u21 Z2710 21) 37),Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,Z5354,Z1202,Z1202⟩,⟨(R Z2140 u44 44),(R (R Z7533 u18 18) u82 82),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z6794 u18 18) u82 82),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2403,(R (R Z7714 u44 44) u108 108),Z2403,Z2403⟩,Z3200⟩,⟨⟨Z688,Z4676,Z688,Z688⟩,⟨(R u91 Z1592 91),Z6982,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2619 u59 59),Z7813,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3317⟩,⟨⟨Z1014,(R (R Z4849 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1830,(R (R Z7205 u18 18) u82 82),Z1830,Z1830⟩,(R u56 Z2768 56),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4002 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5452,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2982 121)⟩,⟨⟨Z497,Z4360,Z497,Z497⟩,⟨Z1513,Z6827,Z1513,Z1513⟩,⟨Z2438,Z7746,Z2438,Z2438⟩,Z3240⟩,⟨⟨(R u13 Z735 13),(R (R Z4756 u8 8) u72 72),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1643,(R (R Z7021 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2651,Z7835,Z2651,Z2651⟩,Z3378⟩,⟨⟨(R u21 Z1049 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1867,Z7244,Z1867,Z1867⟩,Z2824,Z3718⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4042 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5596,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2313 101),Z7644,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z550 91),Z4470,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1535,Z6858,Z1535,Z1535⟩,⟨(R Z2482 u108 108),Z7765,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3268⟩,⟨⟨(R u80 Z816 80),(R (R Z4783 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1712,(R (R Z7085 u18 18) u82 82),Z1712,Z1712⟩,Z2677,Z3446⟩,⟨⟨Z1115,Z5089,Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z7284,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2869 56),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5125,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1970 37),Z7292,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2874 56)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4054,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1388 91),Z5675,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z7650,Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨Z1540,(R (R Z6866 u44 44) u108 108),Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z7771,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u80 Z826 80),(R (R Z4789 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1737 u38 38),(R (R Z7091 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2688,Z3510⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,Z5177,Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R (R Z7520 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z326 u5 5),Z4164,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1424 91),Z5805,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u102 102),Z7683,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3186⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4596,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u27 Z1565 27),(R (R Z6948 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2581,Z7792,Z2581,Z2581⟩,Z3297⟩,⟨⟨(R u91 Z977 91),(R (R Z4835 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1813 u103 103),(R (R Z7152 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u101 Z2732 101),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3974 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1216 56),Z5377,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2161,(R (R Z7540 u18 18) u82 82),Z2161,Z2161⟩,(R u57 Z2955 57)⟩,⟨⟨Z472,Z4296,Z472,Z472⟩,⟨Z1502,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),Z1502,Z1502⟩,⟨Z2415,Z7721,Z2415,Z2415⟩,Z3205⟩,⟨⟨(R u80 Z709 80),Z4704,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1606,Z6995,Z1606,Z1606⟩,⟨Z2630,(R (R Z7822 u44 44) u108 108),Z2630,Z2630⟩,Z3327⟩,⟨⟨Z1032,(R (R Z4858 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1847,(R (R Z7210 u18 18) u82 82),Z1847,Z1847⟩,Z2797,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1345,Z5470,Z1345,Z1345⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7560 u18 18) u82 82),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨Z1518,Z6839,Z1518,Z1518⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7752 u44 44) u108 108),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3251⟩,⟨⟨(R u80 Z759 80),(R (R Z4762 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1649 80),Z7029,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2656,Z3386⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4903 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R Z7258 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2856 u103 103) u120 120),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5135,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z7504 u18 18) u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2878 56)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4096,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1395 27),Z5711,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z7665,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z589 u44 44),Z4520,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1545,Z6872,Z1545,Z1545⟩,⟨Z2541,(R (R Z7776 u44 44) u108 108),Z2541,Z2541⟩,Z3277⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1759 u102 102),Z7107,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2695 u120 120),Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1195 u85 85),Z5184,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z7525 u18 18) u82 82),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z352 u103 103),Z4202,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1428 91),Z5855,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u102 102),Z7696,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3193⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨(R u27 Z1572 27),(R (R Z6956 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u82 82),(R (R Z7799 u44 44) u108 108),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3306⟩,⟨⟨Z985,(R (R Z4840 u8 8) u72 72),Z985,Z985⟩,⟨Z1818,(R (R Z7156 u44 44) u108 108),Z1818,Z1818⟩,(R Z2748 u85 85),Z3620⟩⟩,⟨⟨⟨Z88,(R (R Z3982 u8 8) u72 72),Z88,Z88⟩,⟨Z1229,Z5409,Z1229,Z1229⟩,⟨(R Z2165 u108 108),(R (R Z7544 u18 18) u82 82),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z481,Z4316,Z481,Z481⟩,⟨Z1506,(R (R Z6803 u18 18) u82 82),Z1506,Z1506⟩,⟨(R Z2429 u103 103),(R (R Z7734 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3209⟩,⟨⟨(R u80 Z713 80),Z4732,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1631 u16 16),Z7008,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2642 u123 123),(R (R Z7826 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3352⟩,⟨⟨(R Z1036 u82 82),(R (R Z4866 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1854,(R (R Z7231 u44 44) u108 108),Z1854,Z1854⟩,(R Z2804 u102 102),Z3689⟩⟩,⟨⟨⟨Z161,(R (R Z4023 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1356 u89 89),Z5496,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2276,(R (R Z7565 u18 18) u82 82),Z2276,Z2276⟩,(R Z3100 u123 123)⟩,⟨⟨Z511,Z4428,Z511,Z511⟩,⟨Z1525,Z6848,Z1525,Z1525⟩,⟨Z2469,Z7757,Z2469,Z2469⟩,(R Z3260 u123 123)⟩,⟨⟨(R u80 Z804 80),(R (R Z4768 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1654,Z7036,Z1654,Z1654⟩,Z2661,Z3432⟩,⟨⟨(R u21 Z1098 21),Z5067,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7272 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u56 Z2862 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1152 21),Z5148,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7509 u18 18) u82 82),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R u56 Z2884 56)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4124,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u27 Z1399 27),Z5737,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),(R (R Z7670 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3173⟩,⟨⟨(R u80 Z602 80),Z4536,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1549,Z6900,Z1549,Z1549⟩,⟨(R Z2563 u18 18),(R (R Z7780 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u27 Z941 27),(R (R Z4806 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z7124,Z1765,Z1765⟩,Z2700,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,Z5199,Z1199,Z1199⟩,⟨Z2134,(R (R Z7530 u18 18) u82 82),Z2134,Z2134⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z434 65),Z4228,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z6750 u18 18) u82 82),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2389,(R (R Z7705 u44 44) u108 108),Z2389,Z2389⟩,Z3197⟩,⟨⟨(R u13 Z679 13),Z4664,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u91 Z1586 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7804,Z2594,Z2594⟩,(R Z3314 u120 120)⟩,⟨⟨Z1008,(R (R Z4846 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1824,Z7168,Z1824,Z1824⟩,Z2758,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3992 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5432,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2169 u108 108),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z491,Z4344,Z491,Z491⟩,⟨Z1510,Z6823,Z1510,Z1510⟩,⟨(R Z2434 u103 103),(R (R Z7741 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3234 u59 59)⟩,⟨⟨Z717,(R (R Z4752 u8 8) u72 72),Z717,Z717⟩,⟨(R u80 Z1640 80),(R (R Z7018 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2647,(R (R Z7830 u44 44) u108 108),Z2647,Z2647⟩,Z3373⟩,⟨⟨(R Z1041 u82 82),(R (R Z4882 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1863,Z7238,Z1863,Z1863⟩,(R u56 Z2813 56),Z3696⟩⟩,⟨⟨⟨Z183,(R (R Z4032 u8 8) u72 72),Z183,Z183⟩,⟨(R u27 Z1364 27),Z5508,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z7637,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3105⟩,⟨⟨(R u91 Z544 91),Z4452,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1532,Z6852,Z1532,Z1532⟩,⟨(R u80 Z2476 80),Z7762,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3265⟩,⟨⟨(R u80 Z810 80),(R (R Z4777 u8 8) u72 72),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7050,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2666 56),Z3441⟩,⟨⟨(R u21 Z1105 21),Z5083,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),(R (R Z7276 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u56 Z2866 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z5171,Z1167,Z1167⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4148,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1404 27),Z5774,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,Z7675,Z2367,Z2367⟩,Z3180⟩,⟨⟨(R Z615 u108 108),Z4564,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1554 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2570,Z7785,Z2570,Z2570⟩,Z3291⟩,⟨⟨(R u91 Z967 91),(R (R Z4814 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1789,Z7135,Z1789,Z1789⟩,(R u37 (R u21 Z2716 21) 37),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1205 56),Z5361,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2148,(R (R Z7534 u18 18) u82 82),Z2148,Z2148⟩,(R u57 Z2951 57)⟩,⟨⟨Z460,Z4268,Z460,Z460⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z6795 u18 18) u82 82),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨Z2404,(R (R Z7715 u44 44) u108 108),Z2404,Z2404⟩,Z3201⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨(R u91 Z1596 91),(R (R Z6985 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,(R (R Z7818 u44 44) u108 108),Z2621,Z2621⟩,Z3319⟩,⟨⟨(R Z1015 u18 18),(R (R Z4851 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1831,(R (R Z7206 u18 18) u82 82),Z1831,Z1831⟩,(R Z2778 u38 38),Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4004 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z5461,Z1307,Z1307⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7554 u18 18) u82 82),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z2998⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨Z1514,(R (R Z6832 u44 44) u108 108),Z1514,Z1514⟩,⟨Z2443,(R (R Z7748 u44 44) u108 108),Z2443,Z2443⟩,Z3241⟩,⟨⟨(R u13 Z739 13),(R (R Z4757 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u80 Z1644 80),Z7022,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u56 Z2652 56),Z7838,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3380⟩,⟨⟨(R u21 Z1051 21),(R (R Z4888 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1868 u108 108),(R (R Z7250 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2845,Z3719⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4044 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z7645 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),Z4472,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1536,Z6859,Z1536,Z1536⟩,⟨(R u57 Z2490 57),Z7766,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u80 Z819 80),(R (R Z4784 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1726,(R (R Z7086 u18 18) u82 82),Z1726,Z1726⟩,Z2681,Z3447⟩,⟨⟨Z1135,Z5090,Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z7287,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2870 56),Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24718 ok24718)
